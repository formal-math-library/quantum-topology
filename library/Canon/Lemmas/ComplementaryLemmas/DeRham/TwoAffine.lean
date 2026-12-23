import Canon.Lemmas.ComplementaryLemmas.DeRham.Cech
import Canon.Lemmas.ComplementaryLemmas.DeRham.Descent
import Canon.Lemmas.ComplementaryLemmas.DeRham.FormsMap
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Functions and one-forms through two affine opens

Functions and one-forms glue on two affine opens that cover an affine open, and functions on the
common part are differences of functions on the two. So the cocycles on any family of affine opens
of a separated scheme are determined by two of them that cover the scheme.

## Main results

* `ComplementaryLemmas.DeRham.exists_sub_eq`: functions on the common part of two affine opens.
* `ComplementaryLemmas.DeRham.existsUnique_restrictKaehler_eq`: one-forms glue.
* `ComplementaryLemmas.DeRham.existsUnique_cechZero_eq`, `ComplementaryLemmas.DeRham.exists_cechOne_eq_zero`,
  `ComplementaryLemmas.DeRham.existsUnique_restrictKaehler_sub_eq`: cocycles on a family of opens.
* `ComplementaryLemmas.DeRham.exists_globalOneForms`: frames of the one-forms on two affine opens that
  cover a scheme extend to all affine opens.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential

namespace ComplementaryLemmas.DeRham

attribute [local instance] sectionsAlgebra

variable {R : Type u} [CommRing R] (X : Over (Spec (.of R)))

/-- Restriction of functions between affine opens is étale. -/
theorem etale_restrictSections {U V : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : (restrictSections X h).toRingHom.Etale := by
  have e : (𝟙 X.left : X.left ⟶ X.left).appLE U V h = X.left.presheaf.map (homOfLE h).op :=
    Category.id_comp _
  change (X.left.presheaf.map (homOfLE h).op).hom.Etale
  exact e ▸ HasRingHomProperty.appLE @Etale (𝟙 X.left) inferInstance ⟨U, hU⟩ ⟨V, hV⟩ h

variable {X} in
/-- A function on a part of an affine open becomes a function on it after multiplication by a power
of a function that vanishes outside the part. -/
theorem exists_restrictSections_eq_pow_mul {U V W : X.left.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hVU : V ≤ U) (hWV : W ≤ V) {f : Γ(X.left, U)}
    (hf : V ⊓ X.left.basicOpen f ≤ W) (b : Γ(X.left, W)) :
    ∃ (n : ℕ) (a : Γ(X.left, V)),
      restrictSections X hWV a = restrictSections X (hWV.trans hVU) f ^ n * b := by
  have hD : X.left.basicOpen (restrictSections X hVU f) ≤ W :=
    (X.left.basicOpen_res f (homOfLE hVU).op).le.trans hf
  have hD' : X.left.basicOpen (restrictSections X (hWV.trans hVU) f) ≤
      X.left.basicOpen (restrictSections X hVU f) :=
    (X.left.basicOpen_res f (homOfLE (hWV.trans hVU)).op).le.trans
      ((inf_le_inf_right _ hWV).trans (X.left.basicOpen_res f (homOfLE hVU).op).ge)
  obtain ⟨n, a, ha⟩ := exists_eq_pow_mul_of_isAffineOpen X.left V hV (restrictSections X hVU f)
    (restrictSections X hD b)
  have ha : restrictSections X (X.left.basicOpen_le _) a =
      restrictSections X (X.left.basicOpen_le _) (restrictSections X hVU f) ^ n *
        restrictSections X hD b := ha
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X.left hW
    (restrictSections X hWV a - restrictSections X (hWV.trans hVU) f ^ n * b)
    (restrictSections X (hWV.trans hVU) f) (by
      have ha' := congrArg (restrictSections X hD') ha
      change restrictSections X (X.left.basicOpen_le _) _ = 0
      simp only [map_mul, map_pow, map_sub, restrictSections_comp] at ha' ⊢
      rw [ha', sub_self])
  refine ⟨m + n, restrictSections X hVU f ^ m * a, ?_⟩
  rw [map_mul, map_pow, restrictSections_comp, pow_add, mul_assoc, ← sub_eq_zero, ← mul_sub, hm]

/-- **Functions on the common part of two affine opens that cover an affine open** are differences
of functions on them. -/
theorem exists_sub_eq {V W₀ W₁ : X.left.Opens} (hV : IsAffineOpen V) (hW₀ : IsAffineOpen W₀)
    (hW₁ : IsAffineOpen W₁) (hW : IsAffineOpen (W₀ ⊓ W₁)) (h₀ : W₀ ≤ V) (h₁ : W₁ ≤ V)
    (hcov : V ≤ W₀ ⊔ W₁) (b : Γ(X.left, W₀ ⊓ W₁)) : ∃ (b₀ : Γ(X.left, W₀)) (b₁ : Γ(X.left, W₁)),
      restrictSections X inf_le_right b₁ - restrictSections X inf_le_left b₀ = b := by
  let I : Ideal Γ(X.left, V) :=
    { carrier := {a | ∃ (b₀ : Γ(X.left, W₀)) (b₁ : Γ(X.left, W₁)),
        restrictSections X inf_le_right b₁ - restrictSections X inf_le_left b₀ =
          restrictSections X (inf_le_left.trans h₀) a * b}
      zero_mem' := ⟨0, 0, by simp only [map_zero, sub_self, zero_mul]⟩
      add_mem' := by
        rintro a a' ⟨b₀, b₁, h⟩ ⟨b₀', b₁', h'⟩
        refine ⟨b₀ + b₀', b₁ + b₁', ?_⟩
        rw [map_add, map_add, map_add, add_mul, ← h, ← h']
        ring
      smul_mem' := by
        rintro c a ⟨b₀, b₁, h⟩
        refine ⟨restrictSections X h₀ c * b₀, restrictSections X h₁ c * b₁, ?_⟩
        rw [smul_eq_mul, map_mul, map_mul, map_mul, restrictSections_comp, restrictSections_comp,
          mul_assoc, ← h]
        ring }
  have hs : Ideal.span {f : Γ(X.left, V) | X.left.basicOpen f ≤ W₀ ∨ X.left.basicOpen f ≤ W₁} = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.1 fun x hx => by
      obtain h | h := hcov hx
      · obtain ⟨f, hf, hxf⟩ := hV.exists_basicOpen_le ⟨x, h⟩ hx
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, .inl hf⟩, hxf⟩
      · obtain ⟨f, hf, hxf⟩ := hV.exists_basicOpen_le ⟨x, h⟩ hx
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, .inr hf⟩, hxf⟩
  have hI : I = ⊤ := by
    rw [← Ideal.radical_eq_top, ← top_le_iff, ← hs, Ideal.span_le]
    rintro f (hf | hf)
    · obtain ⟨n, b₁, h⟩ := exists_restrictSections_eq_pow_mul hW₁ hW h₁ inf_le_right
        (le_inf (inf_le_right.trans hf) inf_le_left) b
      exact ⟨n, 0, b₁, by rw [map_zero, sub_zero, map_pow, h]⟩
    · obtain ⟨n, b₀, h⟩ := exists_restrictSections_eq_pow_mul hW₀ hW h₀ inf_le_left
        (le_inf inf_le_left (inf_le_right.trans hf)) b
      exact ⟨n, -b₀, 0, by rw [map_zero, map_neg, zero_sub, neg_neg, map_pow, h]⟩
  obtain ⟨b₀, b₁, h⟩ := (Ideal.eq_top_iff_one I).1 hI
  exact ⟨b₀, b₁, by rw [h, map_one, one_mul]⟩

/-- Functions glue on two opens. -/
theorem existsUnique_restrictSections_eq {V W₀ W₁ : X.left.Opens} (h₀ : W₀ ≤ V) (h₁ : W₁ ≤ V)
    (hcov : V ≤ W₀ ⊔ W₁) {b₀ : Γ(X.left, W₀)} {b₁ : Γ(X.left, W₁)}
    (h : restrictSections X (inf_le_left : W₀ ⊓ W₁ ≤ W₀) b₀ = restrictSections X inf_le_right b₁) :
    ∃! a : Γ(X.left, V), restrictSections X h₀ a = b₀ ∧ restrictSections X h₁ a = b₁ := by
  let U : Bool → X.left.Opens := fun i => if i then W₀ else W₁
  obtain ⟨a, ha, -⟩ := X.left.sheaf.existsUnique_gluing' U V
    (fun i => homOfLE (match i with | true => h₀ | false => h₁))
    (hcov.trans (sup_le (le_iSup U true) (le_iSup U false)))
    (fun i => match i with | true => b₀ | false => b₁) (by
      intro i j
      cases i <;> cases j
      · rfl
      · have := congrArg (restrictSections X (inf_comm W₁ W₀).le) h.symm
        rwa [restrictSections_comp, restrictSections_comp] at this
      · exact h
      · rfl)
  refine ⟨a, ⟨ha true, ha false⟩, fun a' ⟨h₀', h₁'⟩ => ?_⟩
  exact TopCat.Sheaf.eq_of_locally_eq₂ X.left.sheaf (homOfLE h₀) (homOfLE h₁) hcov _ _
    (h₀'.trans (ha true).symm) (h₁'.trans (ha false).symm)

/-- **One-forms glue on two affine opens** that cover an affine open. -/
theorem existsUnique_restrictKaehler_eq {V W₀ W₁ : X.left.Opens} (hV : IsAffineOpen V)
    (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁) (hW : IsAffineOpen (W₀ ⊓ W₁)) (h₀ : W₀ ≤ V)
    (h₁ : W₁ ≤ V) (hcov : V ≤ W₀ ⊔ W₁) {w₀ : Ω[Γ(X.left, W₀)⁄R]} {w₁ : Ω[Γ(X.left, W₁)⁄R]}
    (h : restrictKaehler X (inf_le_left : W₀ ⊓ W₁ ≤ W₀) w₀ = restrictKaehler X inf_le_right w₁) :
    ∃! w : Ω[Γ(X.left, V)⁄R], restrictKaehler X h₀ w = w₀ ∧ restrictKaehler X h₁ w = w₁ :=
  existsUnique_formsMap_eq (etale_restrictSections X hV hW₀ h₀)
    (etale_restrictSections X hV hW₁ h₁) (etale_restrictSections X hV hW (inf_le_left.trans h₀))
    (AlgHom.ext (restrictSections_comp X h₀ inf_le_left))
    (AlgHom.ext (restrictSections_comp X h₁ inf_le_right))
    (existsUnique_restrictSections_eq X h₀ h₁ hcov)
    (exists_sub_eq X hV hW₀ hW₁ hW h₀ h₁ hcov) h

section Cover

variable {X} {ι : Type*} {U : ι → X.left.Opens} {i₀ i₁ : ι} (hcov : U i₀ ⊔ U i₁ = ⊤)

include hcov

private theorem le_sup (V : X.left.Opens) : V ≤ V ⊓ U i₀ ⊔ V ⊓ U i₁ := by
  rw [← inf_sup_left, hcov, inf_top_eq]

/-- **Functions through two opens.** A cocycle of functions on a family of opens is the coboundary
of a unique family of functions with given values on two opens that cover `X`. -/
theorem existsUnique_cechZero_eq {f : ∀ i j, Γ(X.left, U i ⊓ U j)} (hf : cechOne X U f = 0)
    {g₀ : Γ(X.left, U i₀)} {g₁ : Γ(X.left, U i₁)}
    (h : restrictSections X inf_le_right g₁ - restrictSections X inf_le_left g₀ = f i₀ i₁) :
    ∃! g, cechZero X U g = f ∧ g i₀ = g₀ ∧ g i₁ = g₁ := by
  obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := existsUnique_of_cocycle (F := fun V => Γ(X.left, V))
    (ρ := fun h => (restrictSections X h : _ →+ _)) (P := fun _ => True)
    (restrictSections_comp X) (restrictSections_self X _)
    (fun V _ => existsUnique_restrictSections_eq X inf_le_left inf_le_left (le_sup hcov V))
    (fun _ => trivial) (fun _ _ => trivial) (cocycle_functions hf) h
  exact ⟨g, ⟨funext fun i => funext fun j => hg i j, hg'⟩, fun g' ⟨h, h'⟩ =>
    hu g' ⟨fun i j => congrFun (congrFun h i) j, h'⟩⟩

variable [X.left.IsSeparated] (hU : ∀ i, IsAffineOpen (U i))

include hU

/-- **One-forms through two affine opens.** For a cocycle of functions on a family of affine opens
there is a unique family of one-forms that differ by the differentials of the functions and have
given values on two opens that cover `X`. -/
theorem existsUnique_restrictKaehler_sub_eq {f : ∀ i j, Γ(X.left, U i ⊓ U j)}
    (hf : cechOne X U f = 0) {w₀ : Ω[Γ(X.left, U i₀)⁄R]} {w₁ : Ω[Γ(X.left, U i₁)⁄R]}
    (h : restrictKaehler X inf_le_right w₁ - restrictKaehler X inf_le_left w₀ = D R _ (f i₀ i₁)) :
    ∃! w : ∀ i, Ω[Γ(X.left, U i)⁄R], (∀ i j, restrictKaehler X inf_le_right (w j) -
      restrictKaehler X inf_le_left (w i) = D R _ (f i j)) ∧ w i₀ = w₀ ∧ w i₁ = w₁ :=
  existsUnique_of_cocycle (F := fun V => Ω[Γ(X.left, V)⁄R])
    (ρ := fun h => (restrictKaehler X h).toAddMonoidHom) (P := IsAffineOpen)
    (restrictKaehler_comp X) (restrictKaehler_self X _)
    (fun V hV => existsUnique_restrictKaehler_eq X hV (hV.inf (hU i₀)) (hV.inf (hU i₁))
      ((hV.inf (hU i₀)).inf (hV.inf (hU i₁))) inf_le_left inf_le_left (le_sup hcov V))
    hU (fun i j => (hU i).inf (hU j)) (fun i j k => by
      change restrictKaehler X _ (D R _ (f j k)) - restrictKaehler X _ (D R _ (f i k)) +
        restrictKaehler X _ (D R _ (f i j)) = 0
      rw [restrictKaehler_D, restrictKaehler_D, restrictKaehler_D, ← map_sub, ← map_add,
        cocycle_functions hf, map_zero]) h

/-- Every function on the common part of two affine opens that cover `X` is the value of a cocycle
of functions, up to functions on the two opens. -/
theorem exists_cechOne_eq_zero (b : Γ(X.left, U i₀ ⊓ U i₁)) :
    ∃ f, cechOne X U f = 0 ∧ ∃ g₀ g₁, f i₀ i₁ =
      b + restrictSections X inf_le_right g₁ - restrictSections X inf_le_left g₀ := by
  obtain ⟨f, hf, h⟩ := exists_cocycle (F := fun V => Γ(X.left, V))
    (ρ := fun h => (restrictSections X h : _ →+ _)) (P := IsAffineOpen)
    (restrictSections_comp X) (restrictSections_self X _)
    (fun V _ => existsUnique_restrictSections_eq X inf_le_left inf_le_left (le_sup hcov V))
    hU (fun i j => (hU i).inf (hU j))
    (fun V hV => exists_sub_eq X hV (hV.inf (hU i₀)) (hV.inf (hU i₁))
      ((hV.inf (hU i₀)).inf (hV.inf (hU i₁))) inf_le_left inf_le_left (le_sup hcov V))
    (fun i j k => ((hU i).inf (hU j)).inf (hU k)) b
  exact ⟨f, funext fun i => funext fun j => funext fun k => hf i j k, h⟩

end Cover

section Frame

/-- If all one-forms are multiples of one of them, they are closed. -/
theorem exteriorDerivative_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {w₀ : Ω[S⁄R]} (h : Function.Surjective fun a : S => a • w₀) (w : Ω[S⁄R]) :
    exteriorDerivative R S w = 0 := by
  suffices ∀ a : S, exteriorDerivative R S (a • w) = 0 by simpa using this 1
  have hw : w ∈ Submodule.span S (Set.range (D R S)) := by
    rw [span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    intro a
    obtain ⟨a', ha⟩ := h (D R S a)
    obtain ⟨b', hb⟩ := h (D R S b)
    rw [exteriorDerivative_smul_D, ← ha, ← hb]
    simp
  | zero => simp
  | add x y _ _ hx hy => intro a; rw [smul_add, map_add, hx, hy, add_zero]
  | smul b x _ hx => intro a; rw [smul_smul, hx]

/-- A one-form on an affine open is a frame if it is one on two affine opens that cover it. -/
theorem bijective_smul_of_restrict {V W₀ W₁ : X.left.Opens} (hV : IsAffineOpen V)
    (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁) (hW : IsAffineOpen (W₀ ⊓ W₁)) (h₀ : W₀ ≤ V)
    (h₁ : W₁ ≤ V) (hcov : V ≤ W₀ ⊔ W₁) {w : Ω[Γ(X.left, V)⁄R]}
    (hw₀ : Function.Bijective fun a : Γ(X.left, W₀) => a • restrictKaehler X h₀ w)
    (hw₁ : Function.Bijective fun a : Γ(X.left, W₁) => a • restrictKaehler X h₁ w) :
    Function.Bijective fun a : Γ(X.left, V) => a • w := by
  constructor
  · intro a b hab
    have hc : restrictSections X (inf_le_left : W₀ ⊓ W₁ ≤ _) (restrictSections X h₀ b) =
        restrictSections X inf_le_right (restrictSections X h₁ b) := by
      rw [restrictSections_comp, restrictSections_comp]
    refine (existsUnique_restrictSections_eq X h₀ h₁ hcov hc).unique ⟨hw₀.1 ?_, hw₁.1 ?_⟩ ⟨rfl, rfl⟩
    · have := congrArg (restrictKaehler X h₀) hab
      simpa only [restrictKaehler_smul] using this
    · have := congrArg (restrictKaehler X h₁) hab
      simpa only [restrictKaehler_smul] using this
  · intro η
    obtain ⟨a₀, ha₀⟩ := hw₀.2 (restrictKaehler X h₀ η)
    obtain ⟨a₁, ha₁⟩ := hw₁.2 (restrictKaehler X h₁ η)
    have hc : restrictSections X (inf_le_left : W₀ ⊓ W₁ ≤ _) a₀ =
        restrictSections X inf_le_right a₁ := by
      refine (bijective_smul_formsMap (etale_restrictSections X hW₀ hW inf_le_left) hw₀).1 ?_
      have h := congrArg (restrictKaehler X (inf_le_left : W₀ ⊓ W₁ ≤ _)) ha₀
      have h' := congrArg (restrictKaehler X (inf_le_right : W₀ ⊓ W₁ ≤ _)) ha₁
      simp only [restrictKaehler_smul, restrictKaehler_comp] at h h'
      change _ • restrictKaehler X _ (restrictKaehler X _ w) =
        _ • restrictKaehler X _ (restrictKaehler X _ w)
      rw [restrictKaehler_comp, h, h']
    obtain ⟨a, ⟨rfl, rfl⟩, -⟩ := existsUnique_restrictSections_eq X h₀ h₁ hcov hc
    have hc' : restrictKaehler X (inf_le_left : W₀ ⊓ W₁ ≤ _) (restrictKaehler X h₀ η) =
        restrictKaehler X inf_le_right (restrictKaehler X h₁ η) := by
      rw [restrictKaehler_comp, restrictKaehler_comp]
    exact ⟨a, (existsUnique_restrictKaehler_eq X hV hW₀ hW₁ hW h₀ h₁ hcov hc').unique
      ⟨(restrictKaehler_smul X h₀ a w).trans ha₀, (restrictKaehler_smul X h₁ a w).trans ha₁⟩
      ⟨rfl, rfl⟩⟩

variable {X} [X.left.IsSeparated] {W₀ W₁ : X.left.affineOpens} (hcov : W₀.1 ⊔ W₁.1 = ⊤)

include hcov

/-- Frames of the one-forms on two affine opens that cover `X` and agree on the common part extend
to a frame on all affine opens. -/
theorem exists_globalOneForms {w₀ : Ω[Γ(X.left, W₀.1)⁄R]} {w₁ : Ω[Γ(X.left, W₁.1)⁄R]}
    (h : restrictKaehler X (inf_le_left : W₀.1 ⊓ W₁.1 ≤ W₀.1) w₀ =
      restrictKaehler X inf_le_right w₁)
    (hw₀ : Function.Bijective fun a : Γ(X.left, W₀.1) => a • w₀)
    (hw₁ : Function.Bijective fun a : Γ(X.left, W₁.1) => a • w₁) :
    ∃ w : globalOneForms X, w.1 W₀ = w₀ ∧ w.1 W₁ = w₁ ∧
      ∀ V, Function.Bijective fun a : Γ(X.left, V.1) => a • w.1 V := by
  obtain ⟨w, ⟨hw, rfl, rfl⟩, -⟩ := existsUnique_restrictKaehler_sub_eq
    (U := fun V : X.left.affineOpens => V.1) (f := 0) hcov (fun V => V.2) (map_zero _)
    (w₀ := w₀) (w₁ := w₁) (by rw [h, sub_self]; exact (map_zero _).symm)
  have hw' (U V : X.left.affineOpens) (h : V.1 ≤ U.1) : restrictKaehler X h (w U) = w V := by
    have h' := congrArg (restrictKaehler X (le_inf h le_rfl)) ((hw U V).trans (map_zero _))
    rw [map_sub, restrictKaehler_comp, restrictKaehler_comp, restrictKaehler_self, map_zero] at h'
    exact (sub_eq_zero.1 h').symm
  refine ⟨⟨w, hw'⟩, rfl, rfl, fun V => ?_⟩
  have hb (W : X.left.affineOpens) (hW : Function.Bijective fun a : Γ(X.left, W.1) => a • w W) :
      Function.Bijective fun a : Γ(X.left, V.1 ⊓ W.1) =>
        a • restrictKaehler X (inf_le_left : V.1 ⊓ W.1 ≤ V.1) (w V) := by
    have hVW : IsAffineOpen (V.1 ⊓ W.1) := V.2.inf W.2
    have := bijective_smul_formsMap (etale_restrictSections X W.2 hVW inf_le_right) hW
    rwa [hw' V ⟨_, hVW⟩ inf_le_left, ← hw' W ⟨_, hVW⟩ inf_le_right]
  exact bijective_smul_of_restrict X V.2 (V.2.inf W₀.2) (V.2.inf W₁.2)
    ((V.2.inf W₀.2).inf (V.2.inf W₁.2)) inf_le_left inf_le_left (le_sup hcov V.1)
    (hb W₀ hw₀) (hb W₁ hw₁)

end Frame

end ComplementaryLemmas.DeRham
