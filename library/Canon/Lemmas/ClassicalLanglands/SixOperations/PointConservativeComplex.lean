import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Complexes with a nonzero derived fibre at a point

Let `m` be an ideal of a commutative ring `B`, let `y` be a family of elements of `B`, and let `P`
be a triangulated class of objects of the derived category of `B`-modules whose members have top
cohomology `X` with `m X = X`, as the complexes with zero derived fibre at `m` do.  If each `y j`
maps the common kernel of those before it onto itself on every cohomology module of a member of
`P`, then the common kernel `K` of all the `y j` on the top cohomology has `m K = K` too: the
iterated cone of the `y j` is again a member, and `K` is its top cohomology.  Near a generic point
of the support of a holonomic module this shows that some derived point fibre is nonzero.

## Main results

* `DerivedCategory.smul_torsionBySet_eq_of_coregular`.
* `DerivedCategory.not_prop_of_coregular`.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w u

namespace DerivedCategory

variable {B : Type u} [CommRing B] [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- Multiplication by a scalar in the derived category is multiplication in cohomology. -/
theorem homologyFunctor_map_smul_id (r : B) (L : DerivedCategory (ModuleCat.{u} B)) (n : ℤ) :
    (homologyFunctor (ModuleCat.{u} B) n).map (r • 𝟙 L) = r • 𝟙 ((homologyFunctor (ModuleCat.{u} B) n).obj L) := by
  let K := Q.objPreimage L
  let e : Q.obj K ≅ L := Q.objObjPreimageIso L
  have h : r • 𝟙 L = e.inv ≫ Q.map (r • 𝟙 K) ≫ e.hom := by
    rw [Functor.map_smul, Q.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      Iso.inv_hom_id]
  have hK : HomologicalComplex.homologyMap (r • 𝟙 K) n = r • 𝟙 (K.homology n) := by
    refine Eq.trans ?_ (congrArg (r • ·) (HomologicalComplex.homologyMap_id K n))
    exact ShortComplex.homologyMap_smul
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ) n).map (𝟙 K)) r
  have hQ : (homologyFunctor (ModuleCat.{u} B) n).map (Q.map (r • 𝟙 K)) = r • 𝟙 _ := by
    rw [← cancel_mono ((homologyFunctorFactors (ModuleCat.{u} B) n).hom.app K)]
    refine ((homologyFunctorFactors (ModuleCat.{u} B) n).hom.naturality (r • 𝟙 K)).trans ?_
    change _ ≫ HomologicalComplex.homologyMap (r • 𝟙 K) n = _
    rw [hK]
    erw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
    rfl
  rw [h, Functor.map_comp, Functor.map_comp, hQ, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- Multiplication by an element that is onto in every cohomology module has as cone an object
whose cohomology consists of the kernels, one degree lower. -/
theorem exists_cone_homology_equiv_torsionBy (r : B) {L L₁ : DerivedCategory (ModuleCat.{u} B)}
    (hr : ∀ (q : ℤ) (x : (homologyFunctor (ModuleCat.{u} B) q).obj L), ∃ v, r • v = x)
    {g : L ⟶ L₁} {h : L₁ ⟶ L⟦(1 : ℤ)⟧} (hT : Triangle.mk (r • 𝟙 L) g h ∈ distTriang _) (q : ℤ) :
    Nonempty ((homologyFunctor (ModuleCat.{u} B) q).obj L₁ ≃ₗ[B]
      Submodule.torsionBy B ((homologyFunctor (ModuleCat.{u} B) (q + 1)).obj L) r) := by
  let T₀ := Triangle.mk (r • 𝟙 L) g h
  let δ : (homologyFunctor (ModuleCat.{u} B) q).obj L₁ ⟶
      (homologyFunctor (ModuleCat.{u} B) (q + 1)).obj L :=
    HomologySequence.δ T₀ q (q + 1) rfl
  have hmul (n : ℤ) : ⇑((homologyFunctor (ModuleCat.{u} B) n).map (r • 𝟙 L)) = (r • ·) := by
    rw [homologyFunctor_map_smul_id]
    rfl
  have hinj : Function.Injective δ := by
    rw [← ModuleCat.mono_iff_injective]
    have hepi : Epi ((homologyFunctor (ModuleCat.{u} B) q).map (r • 𝟙 L)) := by
      rw [ModuleCat.epi_iff_surjective, hmul]
      exact hr q
    exact (HomologySequence.exact₃ T₀ hT q (q + 1) rfl).mono_g
      ((HomologySequence.epi_homologyMap_mor₁_iff T₀ hT q).1 hepi)
  have hrange : LinearMap.range δ.hom =
      Submodule.torsionBy B ((homologyFunctor (ModuleCat.{u} B) (q + 1)).obj L) r := by
    ext x
    have h₁ : (homologyFunctor (ModuleCat.{u} B) (q + 1)).map (r • 𝟙 L) x = 0 ↔
        x ∈ LinearMap.range δ.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (HomologySequence.exact₁ T₀ hT q (q + 1) rfl) x
    rw [← h₁, hmul, Submodule.mem_torsionBy_iff]
  exact ⟨(LinearEquiv.ofInjective δ.hom hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

omit [HasDerivedCategory.{w} (ModuleCat.{u} B)] in
/-- A linear isomorphism onto the kernel of `r` carries a common kernel of further elements to
that of all of them. -/
theorem smul_torsionBySet_eq_cons {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N]
    [Module B N] (m : Ideal B) {d : ℕ} (y : Fin (d + 1) → B)
    (e : N ≃ₗ[B] Submodule.torsionBy B M (y 0))
    (h : m • Submodule.torsionBySet B N (Set.range fun j : Fin d => y j.succ) =
      Submodule.torsionBySet B N (Set.range fun j : Fin d => y j.succ)) :
    m • Submodule.torsionBySet B M (Set.range y) = Submodule.torsionBySet B M (Set.range y) := by
  let φ : N →ₗ[B] M := (Submodule.torsionBy B M (y 0)).subtype ∘ₗ e.toLinearMap
  have hinj : Function.Injective φ := Subtype.val_injective.comp e.injective
  have hmap : (Submodule.torsionBySet B N (Set.range fun j : Fin d => y j.succ)).map φ =
      Submodule.torsionBySet B M (Set.range y) := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_torsionBySet_iff, Subtype.forall,
      Set.forall_mem_range]
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨u, hu, rfl⟩ j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact (Submodule.mem_torsionBy_iff _ _).1 (e u).2
      · rw [← φ.map_smul, hu i, map_zero]
    · refine ⟨e.symm ⟨x, (Submodule.mem_torsionBy_iff _ _).2 (hx 0)⟩, fun i => hinj ?_, ?_⟩
      · rw [φ.map_smul, map_zero]
        simp [φ, hx i.succ]
      · simp [φ]
  rw [← hmap, ← Submodule.map_smul'', h]

/-- **The common kernel on the top cohomology of a complex with vanishing fibre.** Let the members
of the triangulated class `P` have top cohomology `X` with `m X = X`.  If on each cohomology
module of a member of `P` in degrees `≤ b` each `y j` maps the common kernel of the preceding ones
onto itself, then the common kernel `K` on the cohomology in degree `b` has `m K = K`. -/
theorem smul_torsionBySet_eq_of_coregular (m : Ideal B)
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} B))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms]
    (hP : ∀ (X : DerivedCategory (ModuleCat.{u} B)) (c : ℤ), P X → X.IsLE c →
      m • (⊤ : Submodule B ((homologyFunctor (ModuleCat.{u} B) c).obj X)) = ⊤) :
    ∀ {d : ℕ} (y : Fin d → B) (L : DerivedCategory (ModuleCat.{u} B)) (b : ℤ), L.IsLE b → P L →
      (∀ (q : ℤ) (j : Fin d) (x : (homologyFunctor (ModuleCat.{u} B) q).obj L), (∀ i < j, y i • x = 0) →
        ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = x) →
      m • Submodule.torsionBySet B ((homologyFunctor (ModuleCat.{u} B) b).obj L) (Set.range y) =
        Submodule.torsionBySet B ((homologyFunctor (ModuleCat.{u} B) b).obj L) (Set.range y) := by
  intro d
  induction d with
  | zero =>
    intro y L b hb hL _
    have htop : Submodule.torsionBySet B ((homologyFunctor (ModuleCat.{u} B) b).obj L) (Set.range y) = ⊤ :=
      eq_top_iff.2 fun x _ => (Submodule.mem_torsionBySet_iff _ _).2 fun a =>
        (Set.range_eq_empty y ▸ a.2 : (a : B) ∈ (∅ : Set B)).elim
    rw [htop]
    exact hP L b hL hb
  | succ d ih =>
    intro y L b hb hL hy
    obtain ⟨L₁, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle (y 0 • 𝟙 L)
    have hL₁ : P L₁ := P.ext_of_isTriangulatedClosed₃ _ hT hL hL
    have hr : ∀ (q : ℤ) (x : (homologyFunctor (ModuleCat.{u} B) q).obj L), ∃ v, y 0 • v = x := fun q x => by
      obtain ⟨v, -, hv⟩ := hy q 0 x fun i hi => absurd hi (Fin.not_lt_zero i)
      exact ⟨v, hv⟩
    have he (q : ℤ) := exists_cone_homology_equiv_torsionBy (y 0) hr hT q
    have hb₁ : L₁.IsLE (b - 1) := by
      rw [isLE_iff]
      intro q hq
      obtain ⟨e⟩ := he q
      have := ModuleCat.isZero_iff_subsingleton.1 ((isLE_iff _ b).1 hb (q + 1) (by omega))
      exact ModuleCat.isZero_iff_subsingleton.2 e.toEquiv.subsingleton
    obtain ⟨e⟩ := he (b - 1)
    rw [Int.sub_add_cancel] at e
    refine smul_torsionBySet_eq_cons m y e (ih (fun j => y j.succ) L₁ (b - 1) hb₁ hL₁
      fun q j x hx => ?_)
    obtain ⟨e'⟩ := he q
    obtain ⟨v, hv, hvj⟩ := hy (q + 1) j.succ (e' x : _) fun i => Fin.cases
      (fun _ => (Submodule.mem_torsionBy_iff _ _).1 (e' x).2)
      (fun l hl => congrArg Subtype.val ((e'.map_smul (y l.succ) x).symm.trans
        ((congrArg e' (hx l (Fin.succ_lt_succ_iff.1 hl))).trans (map_zero e')))) i
    refine ⟨e'.symm ⟨v, (Submodule.mem_torsionBy_iff _ _).2 (hv 0 (Fin.succ_pos j))⟩,
      fun l hl => e'.injective ?_, e'.injective (Subtype.ext ?_)⟩
    · rw [map_smul, LinearEquiv.apply_symm_apply, map_zero]
      exact Subtype.ext (hv l.succ (Fin.succ_lt_succ_iff.2 hl))
    · rw [map_smul, LinearEquiv.apply_symm_apply]
      exact hvj

/-- **A complex with a nonzero derived fibre.** Let the members of the triangulated class `P`
have top cohomology `X` with `m X = X`.  A nonzero object, bounded above, on each cohomology
module of which each `y j` maps the common kernel of those before it onto itself, and the common
kernel `K` of all has `m K ≠ K` unless the module is zero, is not a member. -/
theorem not_prop_of_coregular (m : Ideal B)
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} B))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms]
    (hP : ∀ (X : DerivedCategory (ModuleCat.{u} B)) (c : ℤ), P X → X.IsLE c →
      m • (⊤ : Submodule B ((homologyFunctor (ModuleCat.{u} B) c).obj X)) = ⊤)
    {d : ℕ} (y : Fin d → B) (L : DerivedCategory (ModuleCat.{u} B)) (b : ℤ) (hb : L.IsLE b)
    (hy : ∀ (q : ℤ) (j : Fin d) (x : (homologyFunctor (ModuleCat.{u} B) q).obj L),
      (∀ i < j, y i • x = 0) → ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = x)
    (hK : ∀ q : ℤ, Nontrivial ((homologyFunctor (ModuleCat.{u} B) q).obj L) →
      m • Submodule.torsionBySet B ((homologyFunctor (ModuleCat.{u} B) q).obj L) (Set.range y) ≠
        Submodule.torsionBySet B ((homologyFunctor (ModuleCat.{u} B) q).obj L) (Set.range y))
    (hne : ∃ q : ℤ, Nontrivial ((homologyFunctor (ModuleCat.{u} B) q).obj L)) : ¬ P L := by
  intro hL
  obtain ⟨q, hq, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun q => Nontrivial ((homologyFunctor (ModuleCat.{u} B) q).obj L)) ⟨b, fun q hq => by
      by_contra! hlt
      have := ModuleCat.isZero_iff_subsingleton.1 ((isLE_iff _ b).1 hb q hlt)
      exact not_subsingleton _ this⟩ hne
  refine hK q hq (smul_torsionBySet_eq_of_coregular m P hP y L q ?_ hL hy)
  rw [isLE_iff]
  exact fun i hi => ModuleCat.isZero_iff_subsingleton.2
    (not_nontrivial_iff_subsingleton.1 fun hn => absurd (hmax i hn) (not_le.2 hi))

end DerivedCategory
