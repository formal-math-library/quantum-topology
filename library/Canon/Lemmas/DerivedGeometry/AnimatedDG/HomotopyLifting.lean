import Canon.Lemmas.DerivedGeometry.AnimatedDG.BinaryProduct
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereClasses
import Canon.Lemmas.DerivedGeometry.Postnikov.SubAlgebra

/-!
# Lifting up to homotopy along maps that are bijective on homology

Let `f : R ⟶ S` be a map of commutative dg algebras over a `ℚ`-algebra that is bijective on
homology.  The pairs of an element `r` of `R` and a form on the interval with coefficients in `S`
that starts at `f r` form a dg algebra, whose map to `S` at the end of the interval is surjective
with acyclic kernel.  So a map from a semifree algebra to `S` lifts along `f` up to a homotopy, and
for `S` semifree `f` has a right inverse up to homotopy, again bijective on homology.

* `DerivedGeometry.IsHomologyBijective f`: the hypothesis, on cycles.
* `DerivedGeometry.IsHomologyBijective.exists_homotopy_lift`: the lifting.
* `DerivedGeometry.IsHomologyBijective.of_homotopy`: a right inverse is bijective on homology.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S T : CommDGAlgCat.{u} k}

/-- A map is bijective on homology: every cycle of the target is an image up to a boundary, and a
cycle bounds when its image does. -/
def IsHomologyBijective (f : R ⟶ S) : Prop :=
  (∀ y, S.obj.d y = 0 → ∃ a b, R.obj.d a = 0 ∧ f.hom.toAlgHom a + S.obj.d b = y) ∧
    ∀ a, R.obj.d a = 0 → (∃ b, S.obj.d b = f.hom.toAlgHom a) → ∃ c, R.obj.d c = a

/-- A homotopy `T ⟶ S ⊗ Ω(Δ¹)` moves every cycle by a boundary. -/
theorem exists_d_eq_sub_of_homotopy [Algebra ℚ k] {p q : T ⟶ S}
    (H : T ⟶ (tensorForms S).obj (op ⦋1⦌))
    (h₁ : H ≫ (tensorForms S).map (SimplexCategory.δ 1).op = p ≫ constants S (op ⦋0⦌))
    (h₀ : H ≫ (tensorForms S).map (SimplexCategory.δ 0).op = q ≫ constants S (op ⦋0⦌))
    {t : T.obj.carrier} (ht : T.obj.d t = 0) :
    ∃ b, S.obj.d b = q.hom.toAlgHom t - p.hom.toAlgHom t := by
  obtain ⟨c, z, -, e⟩ := PolynomialForm.exists_cycle_add_boundary (k := k) (m := 1)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d
    (x := formsCoefficients S 1 (H.hom.toAlgHom t))
    (by rw [← formsCoefficients_d, ← H.hom.map_d, ht, map_zero, map_zero])
  have e' : H.hom.toAlgHom t = constForms S (op ⦋1⦌) c +
      (formsAlg S (op ⦋1⦌)).d ((formsCoefficients S 1).symm z) := by
    apply (formsCoefficients S 1).injective
    rw [e, map_add]
    refine congrArg₂ (· + ·) rfl ?_
    refine Eq.symm ((formsCoefficients_d S _).trans ?_)
    rw [LinearEquiv.apply_symm_apply]
  have hv : ∀ (i : Fin 2) (r : T ⟶ S),
      H ≫ (tensorForms S).map (SimplexCategory.δ i).op = r ≫ constants S (op ⦋0⦌) →
      ∃ w, r.hom.toAlgHom t = c + S.obj.d w := fun i r hr => by
    obtain ⟨w, hw⟩ := constForms_zero_bijective.2 ((formsAlgMap S (SimplexCategory.δ i).op).toAlgHom
      ((formsCoefficients S 1).symm z))
    refine ⟨w, constForms_zero_bijective.1 ?_⟩
    rw [show constForms S (op ⦋0⦌) (c + S.obj.d w) = constForms S (op ⦋0⦌) c +
      constForms S (op ⦋0⦌) (S.obj.d w) from
        map_add (CommDGAlgCat.tensorLeftHom S _).toAlgHom c _, ← d_constForms, hw,
      ← (formsAlgMap S _).map_d, ← formsAlgMap_constForms S (SimplexCategory.δ i).op c,
      ← map_add, ← e']
    exact (congrArg (fun φ : T ⟶ (tensorForms S).obj (op ⦋0⦌) => φ.hom.toAlgHom t) hr).symm
  obtain ⟨w₁, hw₁⟩ := hv 1 p h₁
  obtain ⟨w₀, hw₀⟩ := hv 0 q h₀
  exact ⟨w₀ - w₁, by rw [map_sub, hw₁, hw₀, add_sub_add_left_eq_sub]⟩

variable (f : R ⟶ S)

/-- The map `r ↦ f r` to the end of the interval. -/
abbrev pathStart :
    CommDGAlgCat.binaryProduct R ((tensorForms S).obj (op ⦋1⦌)) ⟶ (tensorForms S).obj (op ⦋0⦌) :=
  CommDGAlgCat.binaryFst _ _ ≫ f ≫ constants S (op ⦋0⦌)

/-- The start of a form on the interval. -/
abbrev pathSource :
    CommDGAlgCat.binaryProduct R ((tensorForms S).obj (op ⦋1⦌)) ⟶ (tensorForms S).obj (op ⦋0⦌) :=
  CommDGAlgCat.binarySnd _ _ ≫ (tensorForms S).map (SimplexCategory.δ 0).op

/-- The pairs of `r` and a form that starts at `f r`. -/
def pathSubalgebra :
    Subalgebra k (CommDGAlgCat.binaryProduct R ((tensorForms S).obj (op ⦋1⦌))).obj.carrier :=
  AlgHom.equalizer (pathStart f).hom.toAlgHom (pathSource (R := R)).hom.toAlgHom

theorem decompose_mem_pathSubalgebra :
    ∀ x ∈ pathSubalgebra f, ∀ n : ℤ, (decompose
      (CommDGAlgCat.binaryProduct R ((tensorForms S).obj (op ⦋1⦌))).obj.deg x n :
      (CommDGAlgCat.binaryProduct R ((tensorForms S).obj (op ⦋1⦌))).obj.carrier) ∈
        pathSubalgebra f := by
  intro x hx n
  show (pathStart f).hom.toAlgHom _ = (pathSource (R := R)).hom.toAlgHom _
  rw [CommDGAlgCat.map_decompose, CommDGAlgCat.map_decompose,
    show (pathStart f).hom.toAlgHom x = (pathSource (R := R)).hom.toAlgHom x from hx]

theorem d_mem_pathSubalgebra :
    ∀ x ∈ pathSubalgebra f,
      (CommDGAlgCat.binaryProduct R ((tensorForms S).obj (op ⦋1⦌))).obj.d x ∈ pathSubalgebra f := by
  intro x hx
  show (pathStart f).hom.toAlgHom _ = (pathSource (R := R)).hom.toAlgHom _
  rw [(pathStart f).hom.map_d, (pathSource (R := R)).hom.map_d,
    show (pathStart f).hom.toAlgHom x = (pathSource (R := R)).hom.toAlgHom x from hx]

/-- The dg algebra of the pairs of `r` and a form that starts at `f r`. -/
def pathAlgebra : CommDGAlgCat.{u} k :=
  CommDGAlgCat.ofSubalgebra (decompose_mem_pathSubalgebra f) (d_mem_pathSubalgebra f)

/-- The inclusion of the pairs. -/
def pathIncl : pathAlgebra f ⟶ CommDGAlgCat.binaryProduct R ((tensorForms S).obj (op ⦋1⦌)) :=
  CommDGAlgCat.ofSubalgebraIncl (decompose_mem_pathSubalgebra f) (d_mem_pathSubalgebra f)

/-- The end of the form of a pair. -/
def pathEnd : pathAlgebra f ⟶ (tensorForms S).obj (op ⦋0⦌) :=
  pathIncl f ≫ CommDGAlgCat.binarySnd _ _ ≫ (tensorForms S).map (SimplexCategory.δ 1).op

theorem pathIncl_equalizes : pathIncl f ≫ pathStart f = pathIncl f ≫ pathSource :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => x.2))

/-- An element of `S` at the face `1` with `0` at the face `0`. -/
theorem exists_end_lift (s : (formsAlg S (op ⦋0⦌)).carrier) :
    ∃ v : (formsAlg S (op ⦋1⦌)).carrier,
      (formsAlgMap S (SimplexCategory.δ (1 : Fin 2)).op).toAlgHom v = s ∧
        (formsAlgMap S (SimplexCategory.δ (0 : Fin 2)).op).toAlgHom v = 0 := by
  obtain ⟨v, hv₀, hv₁⟩ := PolynomialForm.exists_faceZero_preimage k (n := 0)
    (z := formsCoefficients S 0 s) trivial
  obtain ⟨v, rfl⟩ := (formsCoefficients S 1).surjective v
  have h₀ : (formsAlgMap S (SimplexCategory.δ (0 : Fin 2)).op).toAlgHom v = s :=
    (formsCoefficients S 0).injective ((formsCoefficients_δ S 0 v).trans hv₀)
  have h₁ : (formsAlgMap S (SimplexCategory.δ (1 : Fin 2)).op).toAlgHom v = 0 :=
    (formsCoefficients S 0).injective ((formsCoefficients_δ S 1 v).trans
      ((hv₁ 1 (by decide)).trans (map_zero _).symm))
  obtain ⟨a, rfl⟩ := constForms_zero_bijective.2 s
  exact ⟨constForms S (op ⦋1⦌) a - v, by rw [map_sub, formsAlgMap_constForms, h₁, sub_zero],
    by rw [map_sub, formsAlgMap_constForms, h₀, sub_self]⟩

theorem pathEnd_surjective : Function.Surjective (pathEnd f).hom.toAlgHom := by
  intro s
  obtain ⟨v, hv₀, hv₁⟩ := exists_end_lift s
  refine ⟨⟨((0 : R.obj.carrier), v), ?_⟩, hv₀⟩
  show (f ≫ constants S (op ⦋0⦌)).hom.toAlgHom 0 =
    (formsAlgMap S (SimplexCategory.δ (0 : Fin 2)).op).toAlgHom v
  rw [hv₁]
  exact map_zero _

variable {f} [Algebra ℚ k]

/-- The kernel of the end of the pairs is acyclic. -/
theorem IsHomologyBijective.exists_pathEnd_primitive (hf : IsHomologyBijective f)
    (x : (pathAlgebra f).obj.carrier) (hx : (pathEnd f).hom.toAlgHom x = 0)
    (hdx : (pathAlgebra f).obj.d x = 0) :
    ∃ c, (pathEnd f).hom.toAlgHom c = 0 ∧ (pathAlgebra f).obj.d c = x := by
  obtain ⟨⟨a, w⟩, hm⟩ := x
  replace hm : constForms S (op ⦋0⦌) (f.hom.toAlgHom a) =
      (formsAlgMap S (SimplexCategory.δ (0 : Fin 2)).op).toAlgHom w := hm
  have h₀ : (formsAlgMap S (SimplexCategory.δ (1 : Fin 2)).op).toAlgHom w = 0 := hx
  have hdP := congrArg (fun p => (pathIncl f).hom.toAlgHom p) hdx
  have hda : R.obj.d a = 0 := (congrArg Prod.fst hdP).trans (congrArg Prod.fst (map_zero _))
  have hdw : (formsAlg S (op ⦋1⦌)).d w = 0 :=
    (congrArg Prod.snd hdP).trans (congrArg Prod.snd (map_zero _))
  -- `w` bounds a form that vanishes at the end
  obtain ⟨c, z, -, e⟩ := PolynomialForm.exists_cycle_add_boundary (k := k) (m := 1)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d
    (x := formsCoefficients S 1 w) (by rw [← formsCoefficients_d, hdw, map_zero])
  let y := (formsCoefficients S 1).symm z
  have e' : w = constForms S (op ⦋1⦌) c + (formsAlg S (op ⦋1⦌)).d y := by
    apply (formsCoefficients S 1).injective
    rw [e, map_add]
    refine congrArg₂ (· + ·) rfl ?_
    refine Eq.symm ((formsCoefficients_d S _).trans ?_)
    rw [LinearEquiv.apply_symm_apply]
  have hadd : ∀ (d : SimplexCategoryᵒᵖ) (p q : S.obj.carrier),
      constForms S d (p + q) = constForms S d p + constForms S d q := fun d p q =>
    map_add (CommDGAlgCat.tensorLeftHom S _).toAlgHom p q
  obtain ⟨y₀, hy₀⟩ := constForms_zero_bijective.2
    ((formsAlgMap S (SimplexCategory.δ (1 : Fin 2)).op).toAlgHom y)
  obtain ⟨y₁, hy₁⟩ := constForms_zero_bijective.2
    ((formsAlgMap S (SimplexCategory.δ (0 : Fin 2)).op).toAlgHom y)
  have hc : c = -S.obj.d y₀ := by
    refine eq_neg_of_add_eq_zero_left (constForms_zero_bijective.1 ?_)
    rw [hadd, ← d_constForms, hy₀, ← (formsAlgMap S _).map_d,
      ← formsAlgMap_constForms S (SimplexCategory.δ (1 : Fin 2)).op c, ← map_add, ← e', h₀]
    exact (map_zero (CommDGAlgCat.tensorLeftHom S _).toAlgHom).symm
  have hb : S.obj.d (y₁ - y₀) = f.hom.toAlgHom a := by
    refine constForms_zero_bijective.1 ?_
    rw [hm, e', map_add, formsAlgMap_constForms, (formsAlgMap S _).map_d, ← hy₁, d_constForms,
      ← hadd, hc, map_sub]
    congr 1
    abel
  -- the pair bounds
  obtain ⟨c₀, hc₀⟩ := hf.2 a hda ⟨_, hb⟩
  obtain ⟨a', b, ha', hab⟩ := hf.1 (y₁ - y₀ - f.hom.toAlgHom c₀)
    (by rw [map_sub, hb, ← f.hom.map_d, hc₀, sub_self])
  obtain ⟨v, hv₀, hv₁⟩ := exists_end_lift (S := S) (constForms S (op ⦋0⦌) b)
  let Z : (formsAlg S (op ⦋1⦌)).carrier :=
    y - constForms S (op ⦋1⦌) y₀ - (formsAlg S (op ⦋1⦌)).d (constForms S (op ⦋1⦌) b - v)
  have hZ₁ : (formsAlgMap S (SimplexCategory.δ (0 : Fin 2)).op).toAlgHom Z =
      constForms S (op ⦋0⦌) (f.hom.toAlgHom (c₀ + a')) := by
    have e₁ : f.hom.toAlgHom (c₀ + a') + y₀ + S.obj.d b = y₁ := by
      rw [map_add]
      linear_combination (norm := abel) hab
    simp only [Z, map_sub, (formsAlgMap S _).map_d, formsAlgMap_constForms, hv₁, map_zero,
      sub_zero]
    rw [← hy₁, d_constForms, ← e₁, hadd, hadd]
    abel
  have hZ₀ : (formsAlgMap S (SimplexCategory.δ (1 : Fin 2)).op).toAlgHom Z = 0 := by
    simp only [Z, map_sub, (formsAlgMap S _).map_d, formsAlgMap_constForms, hv₀, ← hy₀, sub_self]
  refine ⟨⟨(c₀ + a', Z), hZ₁.symm⟩, hZ₀, ?_⟩
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show R.obj.d (c₀ + a') = a
    rw [map_add, hc₀, ha', add_zero]
  · show (formsAlg S (op ⦋1⦌)).d Z = w
    simp only [Z, map_sub, (formsAlg S _).d_d, sub_zero]
    rw [e', hc, d_constForms, show constForms S (op ⦋1⦌) (-S.obj.d y₀) =
      -constForms S (op ⦋1⦌) (S.obj.d y₀) from
        map_neg (CommDGAlgCat.tensorLeftHom S _).toAlgHom _]
    abel

/-- **Lifting up to homotopy.** A map from a semifree algebra to the target of a map that is
bijective on homology lifts up to a homotopy. -/
theorem IsHomologyBijective.exists_homotopy_lift (hf : IsHomologyBijective f) (hT : IsSemifree T)
    (t : T ⟶ S) : ∃ (h : T ⟶ R) (H : T ⟶ (tensorForms S).obj (op ⦋1⦌)),
      H ≫ (tensorForms S).map (SimplexCategory.δ 0).op = (h ≫ f) ≫ constants S (op ⦋0⦌) ∧
        H ≫ (tensorForms S).map (SimplexCategory.δ 1).op = t ≫ constants S (op ⦋0⦌) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hT
  obtain ⟨l, hl⟩ := G.exists_lift (fun _ : Unit => pathEnd f)
    (fun _ => t ≫ constants S (op ⦋0⦌))
    (fun i => by
      obtain ⟨b, hb⟩ := pathEnd_surjective f
        ((t ≫ constants S (op ⦋0⦌)).hom.toAlgHom (G.gen i))
      refine ⟨(decompose (pathAlgebra f).obj.deg b (G.degree i : ℤ)).1,
        (decompose (pathAlgebra f).obj.deg b (G.degree i : ℤ)).2, fun _ => ?_⟩
      rw [CommDGAlgCat.map_decompose, hb,
        decompose_of_mem_same _ ((t ≫ constants S (op ⦋0⦌)).hom.map_mem (G.gen_mem i))])
    (fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hdc⟩ := hf.exists_pathEnd_primitive b (hb₀ ()) hdb
      refine ⟨(decompose (pathAlgebra f).obj.deg c (m : ℤ)).1,
        (decompose (pathAlgebra f).obj.deg c (m : ℤ)).2, fun _ => ?_, ?_⟩
      · rw [CommDGAlgCat.map_decompose, hc, decompose_zero]
        rfl
      · rw [CommDGAlgCat.d_decompose, hdc, decompose_of_mem_same _ hb])
  refine ⟨l ≫ pathIncl f ≫ CommDGAlgCat.binaryFst _ _,
    l ≫ pathIncl f ≫ CommDGAlgCat.binarySnd _ _, ?_, ?_⟩
  · have e := congrArg (l ≫ ·) (pathIncl_equalizes f)
    simp only [pathStart, pathSource] at e
    simp only [Category.assoc]
    exact e.symm
  · refine Eq.trans ?_ (hl ())
    simp only [pathEnd, Category.assoc]

/-- A right inverse up to homotopy of a map bijective on homology is bijective on homology. -/
theorem IsHomologyBijective.of_homotopy (hf : IsHomologyBijective f) {g : S ⟶ R}
    {H : S ⟶ (tensorForms S).obj (op ⦋1⦌)}
    (h₀ : H ≫ (tensorForms S).map (SimplexCategory.δ 0).op = (g ≫ f) ≫ constants S (op ⦋0⦌))
    (h₁ : H ≫ (tensorForms S).map (SimplexCategory.δ 1).op = 𝟙 S ≫ constants S (op ⦋0⦌)) :
    IsHomologyBijective g := by
  have key : ∀ y, S.obj.d y = 0 →
      ∃ b, S.obj.d b = y - f.hom.toAlgHom (g.hom.toAlgHom y) :=
    fun y hy => by
      obtain ⟨b, hb⟩ := exists_d_eq_sub_of_homotopy H h₁ h₀ hy
      exact ⟨-b, by exact (map_neg _ _).trans ((congrArg Neg.neg hb).trans (neg_sub _ _))⟩
  refine ⟨fun a ha => ?_, fun y hy ⟨b, hb⟩ => ?_⟩
  · have hfa : S.obj.d (f.hom.toAlgHom a) = 0 := by rw [← f.hom.map_d, ha, map_zero]
    obtain ⟨b, hb⟩ := key _ hfa
    obtain ⟨c, hc⟩ := hf.2 (a - g.hom.toAlgHom (f.hom.toAlgHom a))
      (by rw [map_sub, ← g.hom.map_d, hfa, map_zero, ha, sub_zero])
      ⟨b, hb.trans (map_sub _ _ _).symm⟩
    exact ⟨_, c, hfa, by rw [hc, add_sub_cancel]⟩
  · obtain ⟨b', hb'⟩ := key y hy
    exact ⟨b' + f.hom.toAlgHom b, by rw [map_add, hb', ← f.hom.map_d, hb, sub_add_cancel]⟩

end DerivedGeometry

end
