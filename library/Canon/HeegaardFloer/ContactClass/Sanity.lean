/-
Tests for the class of a generator and for the contact class.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.FloerAnalysis.Naturality.Vertex.Sanity
import Canon.HeegaardFloer.Contact.Sanity
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.FloerTheory.ContactClass.Determination
import Canon.Lemmas.FloerTheory.ContactIsotopy.RotatedForm
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Models.FloerAnalysis.CliffordSpinClassPositive
import Mathlib.Tactic

/-!
# Tests for the contact class

* A generator with one arrow out of it is no cycle and has no class; the head of the arrow has the
  class zero; without differential a generator has one class and it is not zero.
* The class of a cycle that is a combination of generators with classes is the same combination of
  these classes.
* On all generators a class is zero exactly when the generator is a null-homologous cycle in the
  sense of `HeegaardFloer.IsBoundaryGenerator`.
* On the three-sphere the component of a contact class at the diagram of the Hopf band is not zero,
  for every structure of the sphere and every generic path, of which there is one; so zero is not
  the contact class of the standard structure.
* Over the integers a single generator has two classes up to sign, which differ, and zero is none
  of them.
* An integral contact class reduces modulo two, at a contact diagram with its generator in the
  structure, to the contact class over the field with two elements; on the sphere it is not zero
  at the diagram of the Hopf band.
* The negative of an integral contact class is one; two of them agree up to sign at every vertex;
  along an edge it goes to plus or minus itself by the count with signs of the edge.
* A contact class is zero in a structure without a contact generator; where components at single
  vertices determine the elements of the module it is unique; the zero form has the class zero
  alone, over both coefficients.
* Isotopic contact structures have the same contact classes, over both coefficients; so two
  structures of the sphere with different planes share their classes.
* With two parts, one marked, the marked class alone is a contact class, and over the integers
  its signs may differ from vertex to vertex.
-/

namespace HeegaardFloer

namespace ContactClassSanity

open scoped Manifold ContDiff Polynomial Real
open FloerAnalysis

section Algebra

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}

/-- The one level of the hat flavour. -/
abbrev hatLevel : Flavour.hat.levels := ⟨0, rfl⟩

/-- On the hat levels `U` is zero. -/
theorem lowerLevel_hat (v : G × Flavour.hat.levels →₀ R) :
    lowerLevel R G Flavour.hat.levels v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    obtain ⟨x, i, hi⟩ := p
    have hi' : i = 0 := hi
    subst hi'
    have : ((-1 : ℤ)) ∉ Flavour.hat.levels := by
      show ¬ ((-1 : ℤ) = 0)
      norm_num
    simp [lowerLevel, this]

/-- A polynomial in `U` acts on the hat chains by its constant term. -/
theorem smul_of_hat (P : R[X]) (v : G × Flavour.hat.levels →₀ R) :
    P • Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v =
      Module.AEval'.of (lowerLevel R G Flavour.hat.levels) (P.coeff 0 • v) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, hp, hq, Polynomial.coeff_add, add_smul, map_add]
  | monomial n r =>
    rw [← Module.AEval.of_aeval_smul, Polynomial.aeval_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Polynomial.coeff_monomial, if_true]
      rfl
    | succ n =>
      rw [Polynomial.coeff_monomial, if_neg (by omega), zero_smul]
      refine congrArg _ ?_
      show algebraMap R (Module.End R _) r ((lowerLevel R G Flavour.hat.levels ^ (n + 1)) v) = 0
      rw [pow_succ']
      show algebraMap R (Module.End R _) r (lowerLevel R G Flavour.hat.levels _) = 0
      rw [lowerLevel_hat, map_zero]

/-- The pair `[x, 0]` is a stable cycle exactly when its differential vanishes. -/
theorem mem_stableCycles_iff (v : G × Flavour.hat.levels →₀ R) :
    Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v ∈
        stableCycles (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ↔
      levelDifferential c Flavour.hat.levels v = 0 := by
  constructor
  · intro h
    simpa using h 1
  · intro h P
    rw [smul_of_hat, LinearEquiv.symm_apply_apply, map_smul, h, smul_zero]

/-- A generator has a class exactly when it is a cycle, and then only one. -/
theorem exists_isGeneratorClass_iff (x : G) :
    ((∃ h, IsGeneratorClass (c := c) x h) ↔
      levelDifferential c Flavour.hat.levels (Finsupp.single (x, hatLevel) 1) = 0) ∧
    ∀ h h', IsGeneratorClass (c := c) x h → IsGeneratorClass (c := c) x h' → h = h' :=
  ⟨⟨fun ⟨_, hx, _⟩ => (mem_stableCycles_iff _).1 hx,
      fun h => ⟨_, (mem_stableCycles_iff _).2 h, rfl⟩⟩,
    fun _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ => h₁.symm.trans h₂⟩

/-- The class of a generator is zero exactly when the generator is a cycle and a boundary. -/
theorem isGeneratorClass_zero_iff (x : G) :
    IsGeneratorClass (c := c) x 0 ↔
      levelDifferential c Flavour.hat.levels (Finsupp.single (x, hatLevel) 1) = 0 ∧
        Finsupp.single (x, hatLevel) 1 ∈
          LinearMap.range (levelDifferential c Flavour.hat.levels) := by
  have hspan : ∀ v, Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v ∈
      Submodule.span R[X] (Module.AEval'.of (lowerLevel R G Flavour.hat.levels) ''
        (LinearMap.range (levelDifferential c Flavour.hat.levels) :
          Set (G × Flavour.hat.levels →₀ R))) →
        v ∈ LinearMap.range (levelDifferential c Flavour.hat.levels) := by
    intro v hv
    suffices h : ∀ u ∈ Submodule.span R[X] (Module.AEval'.of (lowerLevel R G Flavour.hat.levels) ''
        (LinearMap.range (levelDifferential c Flavour.hat.levels) :
          Set (G × Flavour.hat.levels →₀ R))),
        (Module.AEval'.of (lowerLevel R G Flavour.hat.levels)).symm u ∈
          LinearMap.range (levelDifferential c Flavour.hat.levels) by
      simpa using h _ hv
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨w, hw, rfl⟩ := hu; simpa using hw
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul P a _ ha =>
      obtain ⟨w, rfl⟩ := (Module.AEval'.of (lowerLevel R G Flavour.hat.levels)).surjective a
      rw [smul_of_hat, LinearEquiv.symm_apply_apply]
      exact Submodule.smul_mem _ _ (by simpa using ha)
  constructor
  · rintro ⟨hx, h0⟩
    exact ⟨(mem_stableCycles_iff _).1 hx, hspan _ ((Submodule.Quotient.mk_eq_zero _).1 h0)⟩
  · rintro ⟨h, hr⟩
    exact ⟨(mem_stableCycles_iff _).2 h,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, hr, rfl⟩)⟩

/-- Property: the class of a cycle that is a combination of generators with classes is the same
combination of these classes. -/
theorem mk_eq_sum_of_isGeneratorClass {v : G × Flavour.hat.levels →₀ R}
    (hv : Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v ∈
      stableCycles (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels))
    {h : G → levelHomology c Flavour.hat.levels}
    (hh : ∀ p ∈ v.support, IsGeneratorClass p.1 (h p.1)) :
    (Submodule.Quotient.mk ⟨_, hv⟩ : levelHomology c Flavour.hat.levels) =
      ∑ p ∈ v.support, Polynomial.C (v p) • h p.1 := by
  choose hx hh using hh
  have e : (⟨_, hv⟩ : stableCycles (lowerLevel R G Flavour.hat.levels)
      (levelDifferential c Flavour.hat.levels)) =
      ∑ p ∈ v.support.attach, Polynomial.C (v p) • ⟨_, hx p.1 p.2⟩ := by
    refine Subtype.ext ?_
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_of_hat,
      Polynomial.coeff_C_zero]
    rw [← map_sum, v.support.sum_attach fun p => v p • Finsupp.single (p.1, hatLevel) (1 : R)]
    conv_lhs => rw [← Finsupp.sum_single v]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg (Finsupp.single · (v p)) (Prod.ext rfl (Subtype.ext p.2.2))
  refine (congrArg (Submodule.Quotient.mk (p := _)) e).trans
    (Eq.trans ?_ (v.support.sum_attach fun p => Polynomial.C (v p) • h p.1))
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun p _ =>
    congrArg (Polynomial.C (v p) • ·) (hh p.1 p.2))

/-- Value: with zero coefficients a generator has one class, and it is not zero. -/
theorem isGeneratorClass_no_differential [Nontrivial R] (x : G) :
    (∃ h, IsGeneratorClass (c := fun (_ _ : G) (_ : ℤ) => (0 : R)) x h) ∧
      ¬ IsGeneratorClass (c := fun (_ _ : G) (_ : ℤ) => (0 : R)) x 0 := by
  have hδ : levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) Flavour.hat.levels = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential]
  refine ⟨(exists_isGeneratorClass_iff x).1.2 (by rw [hδ]; rfl), fun h => ?_⟩
  have h' := ((isGeneratorClass_zero_iff x).1 h).2
  rw [hδ, LinearMap.range_zero, Submodule.mem_bot] at h'
  exact one_ne_zero (Finsupp.single_eq_zero.1 h')

end Algebra

/-- The arrow from `false` to `true` at multiplicity zero. -/
def arrow (a b : Bool) (n : ℤ) : ZMod 2 :=
  if a = false ∧ b = true ∧ n = 0 then 1 else 0

/-- Non-example and value: the tail of an arrow has no class and its head has the class zero. -/
theorem isGeneratorClass_arrow :
    (¬ ∃ h, IsGeneratorClass (c := arrow) false h) ∧ IsGeneratorClass (c := arrow) true 0 := by
  have e : ∀ a, levelDifferential arrow Flavour.hat.levels (Finsupp.single (a, hatLevel) 1) =
      if a = false then Finsupp.single (true, hatLevel) 1 else 0 := by
    intro a
    rw [levelDifferential, Finsupp.linearCombination_single, one_smul,
      finsum_eq_single _ (true, hatLevel) fun p hp => ?_]
    · cases a <;> simp [arrow]
    · obtain ⟨b, i, hi⟩ := p
      obtain rfl : i = 0 := hi
      cases b
      · simp [arrow]
      · exact absurd rfl hp
  refine ⟨fun h => ?_, (isGeneratorClass_zero_iff true).2
    ⟨by rw [e]; simp, ⟨Finsupp.single (false, hatLevel) 1, by rw [e]; simp⟩⟩⟩
  have h' := (exists_isGeneratorClass_iff (c := arrow) false).1.1 h
  rw [e, if_pos rfl] at h'
  exact one_ne_zero (Finsupp.single_eq_zero.1 h')

/-- Value: a single generator over the field with two elements has a class that is not zero. -/
theorem isGeneratorClass_single :
    (∃ h, IsGeneratorClass (c := fun (_ _ : Unit) (_ : ℤ) => (0 : ZMod 2)) () h) ∧
      ¬ IsGeneratorClass (c := fun (_ _ : Unit) (_ : ℤ) => (0 : ZMod 2)) () 0 :=
  isGeneratorClass_no_differential ()

/-- Value and non-example: over the integers a single generator has a class, the negative of the
class counts as the class up to sign, zero does not, and the two signs differ. -/
theorem isSignedClass_single :
    ∃ h : levelHomology (fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ)) Flavour.hat.levels,
      IsGeneratorClass () h ∧ IsIntegralContactClass.IsSignedClass () (-h) ∧
        ¬ IsIntegralContactClass.IsSignedClass (c := fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ)) () 0 ∧
        ¬ IsGeneratorClass () (-h) := by
  obtain ⟨⟨h, hh⟩, hne⟩ := isGeneratorClass_no_differential (R := ℤ) ()
  refine ⟨h, hh, Or.inr ((neg_neg h).symm ▸ hh), ?_, fun h' => ?_⟩
  · rintro (h0 | h0)
    · exact hne h0
    · exact hne (neg_zero (G := levelHomology (fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ))
        Flavour.hat.levels) ▸ h0)
  · have he := (exists_isGeneratorClass_iff _).2 _ _ hh h'
    obtain ⟨hx, rfl⟩ := hh
    have h2 := add_eq_zero_iff_eq_neg.2 he
    erw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero] at h2
    have hδ : levelDifferential (fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ)) Flavour.hat.levels = 0 :=
      Finsupp.lhom_ext fun p r => by simp [levelDifferential]
    simp [hδ, Submodule.submoduleOf, ← two_smul ℤ] at h2
    rw [← map_zsmul, LinearEquiv.map_eq_zero_iff, Finsupp.smul_single] at h2
    exact two_ne_zero (Finsupp.single_eq_zero.1 h2)

/-- The class up to sign over the integers reduces modulo two to the class of the generator over
the field with two elements. -/
theorem isModTwoReduction_of_isSignedClass {G : Type*} {c : G → G → ℤ → ℤ}
    {c₂ : G → G → ℤ → ZMod 2} {x : G} {h : levelHomology c Flavour.hat.levels}
    {e : levelHomology c₂ Flavour.hat.levels} (hh : IsIntegralContactClass.IsSignedClass x h)
    (he : IsGeneratorClass x e) : IsModTwoReduction h e := by
  obtain ⟨hw, rfl⟩ := he
  rcases hh with ⟨hv, hh⟩ | ⟨hv, hh⟩
  · exact ⟨⟨_, hv⟩, ⟨_, hw⟩, hh, by simp, rfl⟩
  · refine ⟨-⟨_, hv⟩, ⟨_, hw⟩, ?_, ?_, rfl⟩
    · exact (congrArg Neg.neg hh).trans (neg_neg h)
    · rw [Submodule.coe_neg, map_neg, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        ← Finsupp.single_neg, Finsupp.mapRange_single]
      exact congrArg (Finsupp.single _) (by decide)

/-- On all generators of a diagram the class is zero exactly for a null-homologous cycle. -/
theorem isGeneratorClass_zero_iff_isBoundaryGenerator {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : ↥(torus a ∩ torus b)) :
    IsGeneratorClass (c := fun u v : ↥(torus a ∩ torus b) =>
        levelCount SymmetricProductSpace.mk a b z J (u : SymmetricProductSpace S d) v) x 0 ↔
      IsBoundaryGenerator a b z J x :=
  isGeneratorClass_zero_iff x

/-- Value: with two parts of which one has a marked element of its own, of class one, the family
that is one there and zero in the other part is the one class. -/
theorem model_two_parts (c : Bool → Unit → ZMod 2) :
    IsContactClass.model (G := fun _ _ => Unit) (fun s _ _ => s = true)
        (fun s _ => {_u | s = true}) (fun _ _ _ _ h => h = 1) c ↔
      c = fun s _ => if s = true then 1 else 0 := by
  constructor
  · rintro ⟨h, h'⟩
    funext s u
    cases s
    · by_contra hne
      obtain ⟨_, _, he, -⟩ := h' false u hne
      exact Bool.false_ne_true he
    · exact (h true u () rfl).1 rfl
  · rintro rfl
    refine ⟨fun s u x hs => ⟨fun _ => if_pos hs, fun hx => absurd hs hx⟩, fun s u hne => ?_⟩
    exact ⟨(), (), of_not_not fun hs => hne (if_neg hs), of_not_not fun hs => hne (if_neg hs)⟩

/-- Value: in one part, with a marked element of the part at one vertex and of another part at the
other, the family that is one at the first and zero at the second is the one class. -/
theorem model_two_vertices (c : Unit → Bool → ZMod 2) :
    IsContactClass.model (N := fun _ => Bool) (G := fun _ _ => Unit) (fun _ _ _ => True)
        (fun _ n => {_u | n = true}) (fun _ _ _ _ h => h = 1) c ↔
      c = fun _ n => if n = true then 1 else 0 := by
  constructor
  · rintro ⟨h, -⟩
    funext s n
    cases n
    · exact (h s false () trivial).2 Bool.false_ne_true
    · exact (h s true () trivial).1 rfl
  · rintro rfl
    exact ⟨fun s n x _ => ⟨fun hx => if_pos hx, fun hx => if_neg hx⟩,
      fun s n _ => ⟨true, (), trivial, rfl⟩⟩

/-- Value and non-examples: over the integers, with two vertices and the identity between their
groups, the signs of the class may differ at the two, a multiple three times as large is not
carried to the class, and the part without a marked element carries nothing. -/
theorem integral_model_two_vertices :
    (IsIntegralContactClass.model (N := fun _ : Bool => Bool) (G := fun _ _ => Unit)
        (A := fun _ _ => ℤ) (fun s n _ => s = true ∧ n = false) (fun s _ => {_u | s = true})
        (fun _ _ _ _ h => h = 1 ∨ -h = 1) (fun _ _ _ h => h)
        fun s n => if s = true then (if n = true then -1 else 1) else 0) ∧
    (¬ IsIntegralContactClass.model (N := fun _ : Bool => Bool) (G := fun _ _ => Unit)
        (A := fun _ _ => ℤ) (fun s n _ => s = true ∧ n = false) (fun s _ => {_u | s = true})
        (fun _ _ _ _ h => h = 1 ∨ -h = 1) (fun _ _ _ h => h)
        fun s n => if s = true then (if n = true then 3 else 1) else 0) ∧
    ¬ IsIntegralContactClass.model (N := fun _ : Bool => Bool) (G := fun _ _ => Unit)
        (A := fun _ _ => ℤ) (fun s n _ => s = true ∧ n = false) (fun s _ => {_u | s = true})
        (fun _ _ _ _ h => h = 1 ∨ -h = 1) (fun _ _ _ h => h) fun _ _ => 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · intro s n n'
    cases s <;> cases n <;> cases n' <;> norm_num
  · rintro s n x ⟨rfl, rfl⟩
    exact ⟨fun _ => Or.inl (by simp), fun hx => absurd rfl hx⟩
  · intro s n hne
    cases s
    · simp at hne
    · exact ⟨false, (), ⟨rfl, rfl⟩, rfl⟩
  · have := h.1 true false true
    norm_num at this
  · obtain ⟨_, _, hs, -⟩ := h.2.2 false false one_ne_zero
    exact Bool.false_ne_true hs.1

/-- Images of two elements that agree up to sign agree up to sign. -/
theorem eq_or_eq_neg_of_images {R : Type*} [Ring R] {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A ≃ₗ[R] B) {x y : A} {u v : B} (hxy : x = y ∨ x = -y)
    (hu : f x = u ∨ f x = -u) (hv : f y = v ∨ f y = -v) : u = v ∨ u = -v := by
  have h₁ : u = f x ∨ u = -f x :=
    hu.imp Eq.symm fun h => by rw [h, neg_neg]
  have h₂ : f x = f y ∨ f x = -f y :=
    hxy.imp (congrArg f) fun h => by rw [h, map_neg]
  have h₃ : f y = v ∨ f y = -v := hv
  rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂ <;> rcases h₃ with e₃ | e₃ <;>
    simp [e₁, e₂, e₃]

section Unique

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {w : Y}
  {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Property: a contact class lies in the summands of the structures of the contact generators: in
a structure that none of them belongs to it is zero. -/
theorem isContactClass_eq_zero {c : totalModule (reversedBased o w) Flavour.hat}
    (hc : IsContactClass o w α c) {s : (reversedBased o w).SpinClass}
    (hs : ∀ (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x → x ∉ n.diagram.spinGenerators s) : c s = 0 := by
  refine Subtype.ext (funext fun n => ?_)
  by_contra hne
  obtain ⟨n', x, hx, hG⟩ := hc.2 s n hne
  exact hs n' x hx hG

/-- Property: where the components at single vertices determine an element of the module, as they
do by naturality, the contact class is unique, with no hypothesis on the vertices. -/
theorem isContactClass_unique
    (hinj : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      Function.Injective fun x : floerModule Flavour.hat s => x.1 n)
    {c c' : totalModule (reversedBased o w) Flavour.hat} (hc : IsContactClass o w α c)
    (hc' : IsContactClass o w α c') :
    c = c' := by
  refine DFinsupp.ext fun s => ?_
  by_cases hv : ∃ (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x ∧ x ∈ n.diagram.spinGenerators s
  · obtain ⟨n, x, hx, hG⟩ := hv
    exact hinj s n ((exists_isGeneratorClass_iff _).2 _ _ ((hc.1 s n x hx).1 hG)
      ((hc'.1 s n x hx).1 hG))
  · rw [isContactClass_eq_zero hc fun n x hx hG => hv ⟨n, x, hx, hG⟩,
      isContactClass_eq_zero hc' fun n x hx hG => hv ⟨n, x, hx, hG⟩]

/-- No diagram is a contact diagram of the zero form, which is no contact form. -/
theorem not_isContactDiagram_zero (D : AnalyticDiagram (-o)) (x : D.Generator) :
    ¬ IsContactDiagram o (fun _ => 0) D x := by
  rintro ⟨_, L, ρ, h, -⟩
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨v, hv⟩ := Manifold3.ContactSanity.ne_zero
    (Manifold3.ContactSanity.isContactForm_of_isSupportingOpenBook h) y
  exact hv rfl

/-- Example and non-examples: for the zero form zero is the one contact class. -/
theorem isContactClass_zero_form_iff (c : totalModule (reversedBased o w) Flavour.hat) :
    IsContactClass o w (fun _ => 0) c ↔ c = 0 := by
  refine ⟨fun hc => DFinsupp.ext fun s => isContactClass_eq_zero hc fun n x hx =>
    absurd hx (not_isContactDiagram_zero n.diagram x), ?_⟩
  rintro rfl
  exact ⟨fun s n x hx => absurd hx (not_isContactDiagram_zero n.diagram x),
    fun s n h => absurd rfl h⟩

open scoped Classical in
/-- Example from a compatible family: where the tangent bundle has a frame, a family of one
structure that carries the class of every contact generator, all being of that structure, and has
such a generator, is with zero in the other structures a contact class. -/
theorem isContactClass_of_family {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {s₀ : (reversedBased o w).SpinClass} (g : floerModule Flavour.hat s₀)
    (n₀ : FloerVertex (reversedBased o w) Flavour.hat s₀) (x₀ : n₀.diagram.Generator)
    (hx₀ : IsContactDiagram o α n₀.diagram x₀)
    (hs : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x → x ∈ n.diagram.spinGenerators s₀)
    (hg : ∀ (n : FloerVertex (reversedBased o w) Flavour.hat s₀) (x : n.diagram.Generator)
      (hx : IsContactDiagram o α n.diagram x),
      IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s₀))
        (c := fun u v => levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
          (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1)
        ⟨x, hs s₀ n x hx⟩ (g.1 n)) :
    IsContactClass o w α
      (DirectSum.of (fun s => floerModule (X := reversedBased o w) Flavour.hat s) s₀ g) :=
  FloerTheory.ContactClass.isContactClass_of he g
    (fun h => absurd ⟨n₀, x₀, hx₀, hs s₀ n₀ x₀ hx₀⟩ h) hs hg

/-- Property: the contact class is an invariant of the isotopy class of the structure: isotopic
structures have the same contact classes. -/
theorem isContactClass_isotopic {β : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : Manifold3.IsContactIsotopic o α β) (c : totalModule (reversedBased o w) Flavour.hat) :
    IsContactClass o w α c ↔ IsContactClass o w β c :=
  FloerTheory.ContactIsotopy.isContactClass_iff h c

section Integral

variable {or : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s), n.diagram.Orientations}
  {Ψ : ∀ s (n n' : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or s n') n'.path Flavour.hat (n'.diagram.spinGenerators s)}
  {c : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s)}

/-- Property: the negative of an integral contact class is one. -/
theorem isIntegralContactClass_neg (h : IsIntegralContactClass o w α or Ψ c) :
    IsIntegralContactClass o w α or Ψ fun s n => -c s n := by
  refine ⟨h.1, fun s n n' => ?_, fun s n x hx => ⟨fun hG => ?_, fun hG => ?_⟩, fun s n hne => ?_⟩
  · rcases h.2.1 s n n' with e | e
    · exact Or.inl ((map_neg (Ψ s n n') (c s n)).trans (congrArg Neg.neg e))
    · exact Or.inr ((map_neg (Ψ s n n') (c s n)).trans (congrArg Neg.neg e))
  · show _ ∨ IsGeneratorClass _ (- -c s n)
    rw [neg_neg]
    exact ((h.2.2.1 s n x hx).1 hG).symm
  · show -c s n = 0
    exact (congrArg Neg.neg ((h.2.2.1 s n x hx).2 hG)).trans neg_zero
  · exact h.2.2.2 s n fun h0 => hne ((congrArg Neg.neg h0).trans neg_zero)

/-- Property: two integral contact classes of one signed system agree up to sign at every vertex,
with no hypothesis on the vertices. -/
theorem isIntegralContactClass_unique
    {c' : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s)}
    (h : IsIntegralContactClass o w α or Ψ c) (h' : IsIntegralContactClass o w α or Ψ c')
    (s : (reversedBased o w).SpinClass) (m : FloerVertex (reversedBased o w) Flavour.hat s) :
    c s m = c' s m ∨ c s m = -c' s m := by
  by_cases hv : ∃ (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x ∧ x ∈ n.diagram.spinGenerators s
  · obtain ⟨n, x, hx, hG⟩ := hv
    have hn : c s n = c' s n ∨ c s n = -c' s n := by
      rcases (h.2.2.1 s n x hx).1 hG with e | e <;> rcases (h'.2.2.1 s n x hx).1 hG with e' | e'
      · exact Or.inl ((exists_isGeneratorClass_iff _).2 _ _ e e')
      · exact Or.inr ((exists_isGeneratorClass_iff _).2 _ _ e e')
      · exact Or.inr (neg_eq_iff_eq_neg.1 ((exists_isGeneratorClass_iff _).2 _ _ e e'))
      · exact Or.inl (neg_injective ((exists_isGeneratorClass_iff _).2 _ _ e e'))
    exact eq_or_eq_neg_of_images (Ψ s n m) hn (h.2.1 s n m) (h'.2.1 s n m)
  · refine Or.inl ?_
    rw [not_not.1 fun hne => hv (h.2.2.2 s m hne), not_not.1 fun hne => hv (h'.2.2.2 s m hne)]

/-- Agreement: at a contact diagram with its generator in the structure an integral contact class
reduces modulo two to the contact class over the field with two elements. -/
theorem isIntegralContactClass_reduces {e : totalModule (reversedBased o w) Flavour.hat}
    (h : IsIntegralContactClass o w α or Ψ c) (he : IsContactClass o w α e)
    {s : (reversedBased o w).SpinClass} (n : FloerVertex (reversedBased o w) Flavour.hat s)
    (x : n.diagram.Generator) (hx : IsContactDiagram o α n.diagram x)
    (hs : x ∈ n.diagram.spinGenerators s) : IsModTwoReduction (c s n) ((e s).1 n) :=
  isModTwoReduction_of_isSignedClass ((h.2.2.1 s n x hx).1 hs) ((he.1 s n x hx).1 hs)

/-- Property: over the integers isotopic structures have the same classes up to sign. -/
theorem isIntegralContactClass_isotopic {β : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hi : Manifold3.IsContactIsotopic o α β) :
    IsIntegralContactClass o w α or Ψ c ↔ IsIntegralContactClass o w β or Ψ c :=
  FloerTheory.ContactIsotopy.isIntegralContactClass_iff hi

/-- Property: along an edge that has a map modulo two an integral contact class goes to itself or
its negative by a map assigned to the edge over the integers, the count with signs. -/
theorem isIntegralContactClass_edge (h : IsIntegralContactClass o w α or Ψ c)
    {s : (reversedBased o w).SpinClass} {n n' : FloerVertex (reversedBased o w) Flavour.hat s}
    (μ : ElementaryMove n n') {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : μ.IsMap m.toLinearMap) :
    ∃ g, FarFloer.ContactIndependence.IsSignedEdgeMap μ (or s n) (or s n') g ∧
      (g (c s n) = c s n' ∨ g (c s n) = -c s n') := by
  rcases (h.1 s).2 n n' ⟨μ, m, hm⟩ with e | e
  · exact ⟨_, e, h.2.1 s n n'⟩
  · refine ⟨_, e, (h.2.1 s n n').symm.imp (fun e => ?_) fun e => ?_⟩
    · exact (congrArg Neg.neg e).trans (neg_neg (c s n'))
    · exact congrArg Neg.neg e

/-- Non-example: for the zero form every component of an integral contact class is zero. -/
theorem isIntegralContactClass_zero_form (h : IsIntegralContactClass o w (fun _ => 0) or Ψ c)
    (s : (reversedBased o w).SpinClass) (n : FloerVertex (reversedBased o w) Flavour.hat s) :
    c s n = 0 := by
  by_contra hne
  obtain ⟨n', x, hx, -⟩ := h.2.2.2 s n hne
  exact not_isContactDiagram_zero n'.diagram x hx

end Integral

end Unique

section Sphere

open ContactSanity AnalyticDiagramSanity TorusSphereMaps FloerAnalysis.CliffordGradient

/-- The unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The sphere is connected. -/
local instance connectedSpace_sphere : ConnectedSpace S3 :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)

/-- A diagram whose one marked point is the basepoint has no periodic domain but zero: all its
regions are that of the basepoint. -/
theorem periodicDomain_eq_zero_of_marked {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hm : D.marked = {D.basepoint})
    (φ : M → ℤ)
    (h : Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ)
    (y : M) (hy : y ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i)) : φ y = 0 := by
  obtain ⟨hφ, hb, _⟩ := h
  have hsc := D.isDiagram.complexStructure
  obtain ⟨p, rfl⟩ : y ∈ Set.range D.inclusion := hsc.range_eq ▸ hy.1
  let O : Set D.Surface := (⋃ k, (Set.range ∘ D.lower) k ∪ (Set.range ∘ D.upper) k)ᶜ
  have hoff : ∀ q, q ∈ O → D.inclusion q ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) := by
    intro q hq
    refine ⟨hsc.range_eq ▸ Set.mem_range_self q, ?_⟩
    rintro (h | h) <;> obtain ⟨k, u, hu⟩ := Set.mem_iUnion.1 h <;>
      obtain rfl := hsc.isEmbedding.injective hu
    · exact hq (Set.mem_iUnion_of_mem k (Or.inl ⟨u, rfl⟩))
    · exact hq (Set.mem_iUnion_of_mem k (Or.inr ⟨u, rfl⟩))
  have hp : p ∈ O := by
    intro h
    obtain ⟨k, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := Set.mem_iUnion.1 h
    · exact hy.2 (Or.inl (Set.mem_iUnion_of_mem k ⟨u, congrArg D.inclusion hu⟩))
    · exact hy.2 (Or.inr (Set.mem_iUnion_of_mem k ⟨u, congrArg D.inclusion hu⟩))
  obtain ⟨m, hmm, hmp⟩ := D.meetsEveryRegion p hp
  rw [hm, Set.mem_singleton_iff] at hmm
  subst hmm
  have hmem := (isPreconnected_connectedComponentIn.image D.inclusion
    hsc.isEmbedding.continuous.continuousOn).subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn hp, rfl⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact hoff q (connectedComponentIn_subset _ _ hq))
      ⟨_, hmp, rfl⟩
  exact (hφ _ (hoff p hp) _ hmem).symm.trans (hb _ rfl)

open AnalyticDiagramSanity TorusSphereMaps in
/-- The diagram of the Hopf band has a generic path: the path at the complex structure. -/
theorem nonempty_genericPaths_hopfDiagram {ι : AngleTorus → S3} (hι : IsCliffordEmbedding ι) :
    (GenericPaths (hopfDiagram hι)).Nonempty := by
  have h := (hopfDiagram hι).exists_isNearlySymmetric
  have h0 := AnalyticDiagramSanity.isNearlySymmetric_complexStructure (hopfDiagram hι)
  obtain ⟨J₀, hd, hJ₀⟩ := h
  refine ⟨complexStructurePath (hopfDiagram hι).SymProduct,
    GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
      (hopfDiagram hι).exists_isNearlySymmetric,
    ⟨{F | IsNearlySymmetric (Set.range ∘ (hopfDiagram hι).lower)
        (Set.range ∘ (hopfDiagram hι).upper) (hopfDiagram hι).marked
        (hopfDiagram hι).nearDiagonal (hopfDiagram hι).metric F},
      ⟨⟨Set.univ, isOpen_univ, (Set.inter_univ _).symm⟩, h0, ?_,
        TorusSpheres.isSphereFree _ _ _ _⟩, fun _ _ => h0⟩,
    (VertexSanity.complexStructurePath_mem_genericPaths_clifford hι).2.2⟩
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin ((hopfDiagram hι).genus + 1 - 1) → ℂ)
      (hopfDiagram hι).SymProduct | IsNearlySymmetric (Set.range ∘ (hopfDiagram hι).lower)
        (Set.range ∘ (hopfDiagram hι).upper) (hopfDiagram hι).marked
        (hopfDiagram hι).nearDiagonal (hopfDiagram hι).metric F} =
      NearlySymmetricContractible.structures (hopfDiagram hι).nearDiagonal
        (hopfDiagram hι).metric)).contractibleSpace

open AnalyticDiagramSanity TorusSphereMaps in
/-- The diagram of the Hopf band is a contact diagram of the tilted form, with its generator in
every structure, with no periodic domain and no disk counted. -/
theorem hopf_data :
    ∃ (D : AnalyticDiagram (-(-Manifold.sphereOrientation 3))) (x : D.Generator),
      IsContactDiagram (-Manifold.sphereOrientation 3) Manifold3.TiltedForm.tiltedForm D x ∧
        (∀ s, x ∈ D.spinGenerators s) ∧ (∀ s, D.IsAdmissibleFor Flavour.hat s) ∧
        (GenericPaths D).Nonempty ∧
        (∀ (J : D.StructurePath) (u v : D.Generator) (n : ℤ),
          levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            D.basepoint J u.1 v.1 n = 0) ∧
        ∀ (u v : D.Generator) (φ : WhitneyClass (torus (Set.range ∘ D.lower))
            (torus (Set.range ∘ D.upper)) u.1 v.1),
          ¬ HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
            (Set.range ∘ D.upper) φ 1 := by
  obtain ⟨ι, -, -, -, hι, -, -, -⟩ := exists_clifford_data
  have hι' : IsCliffordEmbedding ι := hι
  obtain ⟨x, hx⟩ := isContactDiagram_hopfDiagram hι'
  have hcoe : ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] := fun u v => by
    rw [hι']
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hopfDiagram hι', x, hx, fun s => ?_, fun s => InvarianceSanity.isAdmissibleFor_of_eq_zero
    _ s (periodicDomain_eq_zero_of_marked _ rfl) _, nonempty_genericPaths_hopfDiagram hι',
    fun J u v n => ?_, fun u v φ => not_hasClassMaslovIndex_one hι' u v φ⟩
  · have hy : x.1 = SymmetricProductSpace.mk
        fun _ : Fin 1 => AngleTorus.mk (Circle.exp π) (Circle.exp π) := by
      have h : x.1 ∈ torus (Set.range ∘ lowerCircle) ∩ torus (Set.range ∘ upperCircle) := x.2
      rw [range_lowerCircle, range_upperCircle, TorusModel.torus_inter_torus] at h
      exact h
    refine ⟨fun _ => AngleTorus.mk (Circle.exp π) (Circle.exp π), hy.symm, ?_⟩
    refine isGeneratorSpinClass_of_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
    · refine Set.Subset.antisymm (Set.range_subset_iff.2 fun u => ?_) fun q hq => ?_
      · rw [lowerPoints_coord_iff]
        show (ι (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) 2 = _ ∧ _
        rw [hcoe]
        simp [Circle.coe_exp, neg_div]
        show (ι (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) 3 = 0
        rw [hcoe]
        simp [Circle.coe_exp]
      · obtain ⟨e2, e3⟩ := (lowerPoints_coord_iff q).1 hq
        have h := Manifold.sum_sq_of_mem_sphere_fin_four q
        rw [e2, e3] at h
        obtain ⟨u, hu, hu'⟩ := exists_circle (a := (q : EuclideanSpace ℝ (Fin 4)) 0)
          (b := (q : EuclideanSpace ℝ (Fin 4)) 1) (by rw [neg_sq, h2] at h; linarith)
        refine ⟨u, Subtype.ext ?_⟩
        show (ι (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) = _
        rw [hcoe]
        ext i
        fin_cases i <;> simp [hu, hu', e2, e3, Circle.coe_exp, neg_div]
    · refine Set.Subset.antisymm (Set.range_subset_iff.2 fun u => ?_) fun q hq => ?_
      · rw [upperPoints_coord_iff]
        show (ι (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) 0 = _ ∧ _
        rw [hcoe]
        simp [Circle.coe_exp, neg_div]
        show (ι (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) 1 = 0
        rw [hcoe]
        simp [Circle.coe_exp]
      · obtain ⟨e0, e1⟩ := (upperPoints_coord_iff q).1 hq
        have h := Manifold.sum_sq_of_mem_sphere_fin_four q
        rw [e0, e1] at h
        obtain ⟨u, hu, hu'⟩ := exists_circle (a := (q : EuclideanSpace ℝ (Fin 4)) 2)
          (b := (q : EuclideanSpace ℝ (Fin 4)) 3) (by rw [neg_sq, h2] at h; linarith)
        refine ⟨u, Subtype.ext ?_⟩
        show (ι (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) = _
        rw [hcoe]
        ext i
        fin_cases i <;> simp [hu, hu', e0, e1, Circle.coe_exp, neg_div]
    all_goals first
      | (show (ι (AngleTorus.mk 1 1) : EuclideanSpace ℝ (Fin 4)) 1 = 0; rw [hcoe]; simp)
      | (show (ι (AngleTorus.mk 1 1) : EuclideanSpace ℝ (Fin 4)) 3 = 0; rw [hcoe]; simp)
      | (show 0 < (ι (AngleTorus.mk 1 1) : EuclideanSpace ℝ (Fin 4)) 0; rw [hcoe]; simp)
      | (show 0 < (ι (AngleTorus.mk 1 1) : EuclideanSpace ℝ (Fin 4)) 2; rw [hcoe]; simp)
      | (rw [lowerPoints_coord_iff]
         show (ι (AngleTorus.mk (Circle.exp π) (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) 2 = _ ∧
           (ι (AngleTorus.mk (Circle.exp π) (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) 3 = 0
         rw [hcoe]; simp [Circle.coe_exp, neg_div])
      | (rw [upperPoints_coord_iff]
         show (ι (AngleTorus.mk (Circle.exp π) (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) 0 = _ ∧
           (ι (AngleTorus.mk (Circle.exp π) (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) 1 = 0
         rw [hcoe]; simp [Circle.coe_exp, neg_div])
  · unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero J
        (fun φ => not_hasClassMaslovIndex_one hι' u v φ) _

/-- Where no disk is counted the component of a contact class at a vertex with the contact
diagram and its generator in the structure of the vertex is not zero. -/
theorem component_ne_zero {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {w : Y}
    {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {c : totalModule (reversedBased o w) Flavour.hat} (hc : IsContactClass o w α c) {s : (reversedBased o w).SpinClass}
    (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator)
    (hx : IsContactDiagram o α n.diagram x) (hs : x ∈ n.diagram.spinGenerators s)
    (hcount : ∀ (u v : n.diagram.Generator) (k : ℤ),
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1 v.1 k = 0) :
    (c s).1 n ≠ 0 := by
  intro h0
  have h : IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s))
      (c := fun u v => levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1)
      ⟨x, hs⟩ ((c s).1 n) := (hc.1 s n x hx).1 hs
  rw [h0] at h
  have hz : (fun u v : ↥(n.diagram.spinGenerators s) => levelCount SymmetricProductSpace.mk
      (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path
        u.1.1 v.1.1) =
      fun _ _ _ => (0 : ZMod 2) :=
    funext fun u => funext fun v => funext fun k => hcount u.1 v.1 k
  have hb := (isGeneratorClass_zero_iff _).1 h
  refine (isGeneratorClass_no_differential (R := ZMod 2)
    (⟨x, hs⟩ : ↥(n.diagram.spinGenerators s))).2 ((isGeneratorClass_zero_iff _).2 ?_)
  rw [← hz]
  exact hb

/-- Over the integers, where no class of disks has index one, the component of a contact class at
a vertex with the contact diagram and its generator in the structure is not zero. -/
theorem integral_component_ne_zero {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {w : Y}
    {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {or : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s), n.diagram.Orientations}
    {Ψ : ∀ s (n n' : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or s n') n'.path Flavour.hat (n'.diagram.spinGenerators s)}
    {c : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s)}
    (hc : IsIntegralContactClass o w α or Ψ c) {s : (reversedBased o w).SpinClass}
    (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator)
    (hx : IsContactDiagram o α n.diagram x) (hs : x ∈ n.diagram.spinGenerators s)
    (hindex : ∀ (u v : n.diagram.Generator) (φ : WhitneyClass
        (torus (Set.range ∘ n.diagram.lower)) (torus (Set.range ∘ n.diagram.upper)) u.1 v.1),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) φ 1) :
    c s n ≠ 0 := by
  intro h0
  have hz : (fun u v : ↥(n.diagram.spinGenerators s) => AnalyticDiagram.integralHomology.count
      SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
      n.diagram.basepoint n.path u.1.1 v.1.1
      (fun φ O => CoherentOrientation.diskSign (or s n) n.path φ O)) = fun _ _ _ => (0 : ℤ) :=
    funext fun u => funext fun v => funext fun k => by
      unfold AnalyticDiagram.integralHomology.count
      split_ifs
      · rfl
      · exact finsum_eq_zero_of_forall_eq_zero fun φ =>
          if_neg fun h => hindex u.1 v.1 φ ((h.1 1).2 rfl)
  have key : ∀ h, h = c s n → IsGeneratorClass (R := ℤ) (G := ↥(n.diagram.spinGenerators s))
      (c := fun u v => AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
        (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path
        u.1.1 v.1.1 (fun φ O => CoherentOrientation.diskSign (or s n) n.path φ O))
      ⟨x, hs⟩ h → False := by
    rintro h rfl hg
    rw [h0] at hg
    refine (isGeneratorClass_no_differential (R := ℤ)
      (⟨x, hs⟩ : ↥(n.diagram.spinGenerators s))).2 ((isGeneratorClass_zero_iff _).2 ?_)
    rw [← hz]
    exact (isGeneratorClass_zero_iff _).1 hg
  rcases (hc.2.2.1 s n x hx).1 hs with h | h
  · exact key _ rfl h
  · exact key _ ((congrArg Neg.neg h0).trans (neg_zero.trans h0.symm)) h

/-- Non-example: zero is not the contact class up to sign of the standard structure of the
sphere: at the diagram of the Hopf band with any generic path no component of one vanishes. -/
theorem exists_not_isIntegralContactClass_zero :
    ∃ D : AnalyticDiagram (-(-Manifold.sphereOrientation 3)), (GenericPaths D).Nonempty ∧
      ∀ or Ψ c, IsIntegralContactClass (-Manifold.sphereOrientation 3) (D.inclusion D.basepoint)
          Manifold3.TiltedForm.tiltedForm or Ψ c → ∀ s, ∃ n, c s n ≠ 0 := by
  refine (fun h => ?_) hopf_data
  obtain ⟨D, x, hx, hs, had, ⟨J, hJ⟩, -, hindex⟩ := h
  exact ⟨D, ⟨J, hJ⟩, fun or Ψ c hc s =>
    ⟨⟨D, J, rfl, had s, hJ⟩, integral_component_ne_zero hc _ x hx (hs s) hindex⟩⟩

/-- Non-example: zero is not the contact class of the standard structure of the sphere, read at
the diagram of the Hopf band with any generic path, and there is such a path. -/
theorem exists_not_isContactClass_zero :
    ∃ D : AnalyticDiagram (-(-Manifold.sphereOrientation 3)), (GenericPaths D).Nonempty ∧
      ∀ J ∈ GenericPaths D, ∀ (c : totalModule (reversedBased (-Manifold.sphereOrientation 3) (D.inclusion D.basepoint))
          Flavour.hat),
        IsContactClass (-Manifold.sphereOrientation 3) (D.inclusion D.basepoint)
          Manifold3.TiltedForm.tiltedForm c → ∀ s, c s ≠ 0 := by
  refine (fun h => ?_) hopf_data
  obtain ⟨D, x, hx, hs, had, hgen, hcount, -⟩ := h
  refine ⟨D, hgen, fun J hJ c hc s h0 => ?_⟩
  let X := reversedBased (-Manifold.sphereOrientation 3) (D.inclusion D.basepoint)
  let n : FloerVertex X Flavour.hat s := ⟨D, J, rfl, had s, hJ⟩
  have hne := component_ne_zero hc n x hx (hs s) (hcount J)
  refine hne ?_
  rw [h0]
  rfl

/-- Property on the sphere: the standard structure and its quarter turn, whose planes differ, have
the same contact classes. -/
theorem isContactClass_quarterTurn :
    (∀ w c, IsContactClass (Manifold.sphereOrientation 3) w Manifold3.ContactSanity.sphereForm c ↔
      IsContactClass (Manifold.sphereOrientation 3) w
        (FloerTheory.ContactIsotopy.turnedForm 0 1) c) ∧
      ∃ x v, FloerTheory.ContactIsotopy.turnedForm 0 1 x (fun _ => v) = 0 ∧
        Manifold3.ContactSanity.sphereForm x (fun _ => v) ≠ 0 :=
  ⟨fun _ c => isContactClass_isotopic
    FloerTheory.ContactIsotopy.isContactIsotopic_sphereForm_quarterTurn c,
    FloerTheory.ContactIsotopy.exists_ker_ne⟩

end Sphere

end ContactClassSanity

end HeegaardFloer
