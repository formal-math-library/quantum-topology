import Canon.Lemmas.SSet.EdgeExtension.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CommaSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Deformation
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingCylinder

/-!
# Arrows from the images of a map to the values of a diagram

For `j : C ⟶ P` and `t : T ⟶ P` the simplicial set `arrowsInto j t` has over `(c, s)` the arrows
from `j c` to `t s`. Deformations of `T` push it forward by composition, and homotopies in `C`
pull it back. So for a vertex of `P` it is a right fibration over `C`, and its fibre over a vertex
`c` is equivalent to its base change along the slice under `c`.

## Main definitions and results

* `SSet.arrowsInto`, with `src`, `tgt`, `cyl`, `ofCyl` and `reindex`
* `SSet.arrowsInto.exists_deformation`: pushing forward along a deformation of `T`.
* `SSet.arrowsInto.exists_lift_src`: pulling back along a homotopy in `C`.
* `SSet.arrowsInto.isRightFibration_src`
* `SSet.arrowsInto.isWeakEquivalence_fibreInclusion`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

variable {C P T T' W : SSet.{u}}

private theorem atTime_zero_swap : atTime 0 W ≫ lift (snd _ _) (fst _ _) = (ι₀ : W ⟶ W ⊗ Δ[1]) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

private theorem atTime_one_swap : atTime 1 W ≫ lift (snd _ _) (fst _ _) = (ι₁ : W ⟶ W ⊗ Δ[1]) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

private theorem ι₀_swap : (ι₀ : W ⟶ W ⊗ Δ[1]) ≫ lift (snd _ _) (fst _ _) = atTime 0 W :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

private theorem ι₁_swap : (ι₁ : W ⟶ W ⊗ Δ[1]) ≫ lift (snd _ _) (fst _ _) = atTime 1 W :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

private theorem range_lift_le_complex {B V : SSet.{u}} {π : B ⟶ T} {ω : V ⟶ T} {a : W ⟶ B} {b
    : W ⟶ V}
    (e : a ≫ π = b ≫ ω) : Subfunctor.range (lift a b) ≤ baseChange.complex ω π := by
  rintro m - ⟨w, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) w

private theorem map_app_cylinder {A B D X : SSet.{u}} (S : A.Subcomplex)
    (k : ((S : SSet.{u}) ⊗ B) ⊗ D ⟶ X) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (a : A.obj m)
    (ha : a ∈ S.obj m) (ha' : A.map θ a ∈ S.obj m') (b : B.obj m) (d : D.obj m) :
    k.app m' ((⟨A.map θ a, ha'⟩, B.map θ b), D.map θ d) = X.map θ (k.app m ((⟨a, ha⟩, b), d)) :=
  NatTrans.naturality_apply k θ (((⟨a, ha⟩, b), d) : (((S : SSet.{u}) ⊗ B) ⊗ D).obj m)

private theorem map_app_pair {A B X : SSet.{u}} (k : A ⊗ B ⟶ X) {m m' : SimplexCategoryᵒᵖ} (θ
    : m ⟶ m')
    (a : A.obj m) (b : B.obj m) :
    k.app m' (A.map θ a, B.map θ b) = X.map θ (k.app m (a, b)) :=
  NatTrans.naturality_apply k θ ((a, b) : (A ⊗ B).obj m)

private theorem app_whiskerRight_comp {A B D X : SSet.{u}} (f : A ⟶ B) (g : B ⊗ D ⟶ X) {m} (x
    : A.obj m)
    (y : D.obj m) : (f ▷ D ≫ g).app m (x, y) = g.app m (f.app m x, y) := rfl

/-- The arrows from the images of `j` to the values of `t`. -/
abbrev arrowsInto (j : C ⟶ P) (t : T ⟶ P) : ((commaSpace j : SSet.{u}) ⊗ T).Subcomplex :=
  baseChange.complex t (commaSpace.finish j)

namespace arrowsInto

variable (j : C ⟶ P) (t : T ⟶ P)

/-- The sources of the arrows, in `C`. -/
def src : (arrowsInto j t : SSet.{u}) ⟶ C :=
  (arrowsInto j t).ι ≫ fst _ _ ≫ commaSpace.start j

/-- The indices of the targets of the arrows. -/
def tgt : (arrowsInto j t : SSet.{u}) ⟶ T :=
  (arrowsInto j t).ι ≫ snd _ _

/-- The tautological cylinder. -/
def cyl : (arrowsInto j t : SSet.{u}) ⊗ Δ[1] ⟶ P :=
  lift (snd _ _) (fst _ _) ≫ commaSpace.cylinder ((arrowsInto j t).ι ≫ fst _ _)

theorem ι₀_cyl : ι₀ ≫ cyl j t = src j t ≫ j := by
  rw [cyl, ← Category.assoc, ι₀_swap, commaSpace.atTime_zero_cylinder]
  rfl

theorem ι₁_cyl : ι₁ ≫ cyl j t = tgt j t ≫ t := by
  rw [cyl, ← Category.assoc, ι₁_swap, commaSpace.atTime_one_cylinder]
  exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2

variable {j t}

/-- A cylinder with sources and targets as a family of arrows. -/
def ofCyl (c : W ⟶ C) (s : W ⟶ T) (h : W ⊗ Δ[1] ⟶ P) (h₀ : ι₀ ≫ h = c ≫ j)
    (h₁ : ι₁ ≫ h = s ≫ t) : W ⟶ (arrowsInto j t : SSet.{u}) :=
  Subcomplex.lift (lift (commaSpace.ofCylinder c (lift (snd _ _) (fst _ _) ≫ h)
      (by rw [← Category.assoc, atTime_zero_swap, h₀])) s) (range_lift_le_complex (by
    rw [← commaSpace.atTime_one_cylinder, commaSpace.cylinder_ofCylinder, ← Category.assoc,
      atTime_one_swap, h₁]))

section

variable (c : W ⟶ C) (s : W ⟶ T) (h : W ⊗ Δ[1] ⟶ P) (h₀ : ι₀ ≫ h = c ≫ j) (h₁ : ι₁ ≫ h = s ≫ t)

theorem ofCyl_src : ofCyl c s h h₀ h₁ ≫ src j t = c := rfl

theorem ofCyl_tgt : ofCyl c s h h₀ h₁ ≫ tgt j t = s := rfl

theorem ofCyl_cyl : ofCyl c s h h₀ h₁ ▷ Δ[1] ≫ cyl j t = h := by
  refine Eq.trans (b := lift (snd _ _) (fst _ _) ≫ commaSpace.cylinder (commaSpace.ofCylinder c
    (lift (snd _ _) (fst _ _) ≫ h) (by rw [← Category.assoc, atTime_zero_swap, h₀]))) rfl ?_
  rw [commaSpace.cylinder_ofCylinder, ← Category.assoc]
  convert Category.id_comp h using 2
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

end

theorem hom_ext {f g : W ⟶ (arrowsInto j t : SSet.{u})} (h₁ : f ≫ src j t = g ≫ src j t)
    (h₂ : f ≫ tgt j t = g ≫ tgt j t) (h₃ : f ▷ Δ[1] ≫ cyl j t = g ▷ Δ[1] ≫ cyl j t) : f = g := by
  rw [← cancel_mono (arrowsInto j t).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ h₂
  refine commaSpace.hom_ext h₁ ?_
  have := congrArg (lift (snd (Δ[1] : SSet.{u}) W) (fst _ _) ≫ ·) h₃
  exact this

/-- Arrows into a pulled back diagram give arrows into the diagram. -/
def reindex {t' : T' ⟶ P} (f : T' ⟶ T) (hf : f ≫ t = t') :
    (arrowsInto j t' : SSet.{u}) ⟶ (arrowsInto j t : SSet.{u}) :=
  Subcomplex.lift (lift ((arrowsInto j t').ι ≫ fst _ _) ((arrowsInto j t').ι ≫ snd _ _ ≫ f))
    (range_lift_le_complex (by
      subst hf
      exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2))

theorem reindex_src {t' : T' ⟶ P} (f : T' ⟶ T) (hf : f ≫ t = t') :
    reindex f hf ≫ src j t = src j t' := rfl

theorem reindex_tgt {t' : T' ⟶ P} (f : T' ⟶ T) (hf : f ≫ t = t') :
    reindex f hf ≫ tgt j t = tgt j t' ≫ f := rfl

theorem reindex_cyl {t' : T' ⟶ P} (f : T' ⟶ T) (hf : f ≫ t = t') :
    reindex f hf ▷ Δ[1] ≫ cyl j t = cyl j t' := rfl

section

variable [Quasicategory P]

/-- A deformation of `T` pushes the arrows forward, by composition. -/
theorem exists_deformation (D : T ⊗ Δ[1] ⟶ T) (hD : ι₀ ≫ D = 𝟙 T) :
    ∃ H : (arrowsInto j t : SSet.{u}) ⊗ Δ[1] ⟶ (arrowsInto j t : SSet.{u}),
      ι₀ ≫ H = 𝟙 _ ∧ H ≫ src j t = fst _ _ ≫ src j t ∧
        H ≫ tgt j t = tgt j t ▷ Δ[1] ≫ D := by
  obtain ⟨S, hS₂, hS₀⟩ := exists_triangle_of_quasicategory (cyl j t) (tgt j t ▷ Δ[1] ≫ D ≫ t)
    (by rw [ι₁_cyl, ι₀_comp_assoc, ← Category.assoc ι₀, hD, Category.id_comp])
  refine ⟨ofCyl (fst _ _ ≫ src j t) (tgt j t ▷ Δ[1] ≫ D)
    (lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ squareToTriangle) ≫ S) ?_ ?_,
    hom_ext ?_ ?_ ?_, ofCyl_src _ _ _ _ _, ofCyl_tgt _ _ _ _ _⟩
  · rw [Category.assoc, ← ι₀_cyl, ← hS₂]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact congrArg (S.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
  · rw [Category.assoc, ← hS₀]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact congrArg (S.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
  · rw [Category.assoc, ofCyl_src, ι₀_fst_assoc, Category.id_comp]
  · rw [Category.assoc, ofCyl_tgt, ι₀_comp_assoc, hD, Category.comp_id, Category.id_comp]
  · rw [id_whiskerRight, Category.id_comp, comp_whiskerRight_assoc, ofCyl_cyl, ← hS₂]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ ?_
    refine congrArg (S.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ ?_))
    change (if stdSimplex.asOrderHom e i = 0 then (0 : Fin 3) else (0 : Fin 2).succ) =
      Fin.succAbove 2 (stdSimplex.asOrderHom e i)
    generalize stdSimplex.asOrderHom e i = x
    fin_cases x <;> rfl

/-- A homotopy in `C` ending at the sources of a family of arrows lifts to one ending at the
family and constant at the targets, extending a given one on a subcomplex. -/
theorem exists_lift_src (W' : W.Subcomplex) (z : W ⟶ (arrowsInto j t : SSet.{u}))
    (c : W ⊗ Δ[1] ⟶ C) (hc : ι₁ ≫ c = z ≫ src j t)
    (Z' : (W' : SSet.{u}) ⊗ Δ[1] ⟶ (arrowsInto j t : SSet.{u}))
    (h₁ : ι₁ ≫ Z' = W'.ι ≫ z) (hsrc : Z' ≫ src j t = W'.ι ▷ Δ[1] ≫ c)
    (htgt : Z' ≫ tgt j t = fst _ _ ≫ W'.ι ≫ z ≫ tgt j t) :
    ∃ Z : W ⊗ Δ[1] ⟶ (arrowsInto j t : SSet.{u}), ι₁ ≫ Z = z ∧ Z ≫ src j t = c ∧
      Z ≫ tgt j t = fst _ _ ≫ z ≫ tgt j t ∧ W'.ι ▷ Δ[1] ≫ Z = Z' := by
  classical
  let zc : W ⊗ Δ[1] ⟶ P := z ▷ Δ[1] ≫ cyl j t
  have zc₁ : ι₁ ≫ zc = z ≫ tgt j t ≫ t := by rw [ι₁_comp_assoc, ι₁_cyl]
  have zc₀ : ι₀ ≫ zc = z ≫ src j t ≫ j := by rw [ι₀_comp_assoc, ι₀_cyl]
  let w' : ((W' : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ P := Z' ▷ Δ[1] ≫ cyl j t
  have w'₀ : ι₀ ≫ w' = W'.ι ▷ Δ[1] ≫ c ≫ j := by
    rw [ι₀_comp_assoc, ι₀_cyl, reassoc_of% hsrc]
  have w'₁ : ι₁ ≫ w' = fst _ _ ≫ W'.ι ≫ z ≫ tgt j t ≫ t := by
    rw [ι₁_comp_assoc, ι₁_cyl, reassoc_of% htgt]
  let Y : SSet.{u} := W ⊗ Δ[1]
  let A : Y.Subcomplex := W'.unionProd ∂Δ[1]
  let γ : ∀ {m}, (Δ[1] ⊗ Y : SSet.{u}).obj m → P.obj m := fun {m} q ↦
    if ∀ i, stdSimplex.asOrderHom q.2.2 i = 0 then (c ≫ j).app m (q.2.1, q.1)
    else if hw : q.2.1 ∈ W'.obj m then w'.app m ((⟨q.2.1, hw⟩, q.1), q.2.2)
    else zc.app m q.2
  have γ_zero : ∀ {m} (q : (Δ[1] ⊗ Y : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom q.2.2 i = 0) → γ q = (c ≫ j).app m (q.2.1, q.1) :=
    fun q h ↦ if_pos h
  have γ_mem : ∀ {m} (q : (Δ[1] ⊗ Y : SSet.{u}).obj m) (hw : q.2.1 ∈ W'.obj m),
      γ q = w'.app m ((⟨q.2.1, hw⟩, q.1), q.2.2) := fun {m} q hw ↦ by
    by_cases h : ∀ i, stdSimplex.asOrderHom q.2.2 i = 0
    · let v : ((W' : SSet.{u}) ⊗ Δ[1]).obj m := (⟨q.2.1, hw⟩, q.1)
      have e₁ : w'.app m (v, q.2.2) = (ι₀ ≫ w').app m v := app_end_zero w' v h
      have e₂ : (ι₀ ≫ w').app m v = (c ≫ j).app m (q.2.1, q.1) := by
        rw [w'₀]
        exact app_whiskerRight_comp W'.ι (c ≫ j) _ _
      exact (if_pos h).trans (e₁.trans e₂).symm
    · exact (if_neg h).trans (dif_pos hw)
  have γ_one : ∀ {m} (q : (Δ[1] ⊗ Y : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom q.1 i = 1) → γ q = zc.app m q.2 := fun {m} q h₁' ↦ by
    by_cases h : ∀ i, stdSimplex.asOrderHom q.2.2 i = 0
    · have a₁ : (c ≫ j).app m (q.2.1, q.1) = (z ≫ src j t ≫ j).app m q.2.1 :=
        (app_end_one (c ≫ j) q.2.1 h₁').trans (by rw [reassoc_of% hc])
      have a₂ : zc.app m (q.2.1, q.2.2) = (z ≫ src j t ≫ j).app m q.2.1 :=
        (app_end_zero zc q.2.1 h).trans (by rw [zc₀])
      exact (γ_zero q h).trans (a₁.trans a₂.symm)
    · by_cases hw : q.2.1 ∈ W'.obj m
      · refine (γ_mem q hw).trans ?_
        refine congrArg (fun a : (arrowsInto j t : SSet.{u}).obj m ↦ (cyl j t).app m (a, q.2.2)) ?_
        exact (app_end_one Z' (⟨q.2.1, hw⟩ : (W' : SSet.{u}).obj m) h₁').trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) _)
      · exact (if_neg h).trans (dif_neg hw)
  have γ_end : ∀ {m} (q : (Δ[1] ⊗ Y : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom q.2.2 i = 1) →
      γ q = (z ≫ tgt j t ≫ t).app m q.2.1 := fun {m} q h₁' ↦ by
    have h : ¬ ∀ i, stdSimplex.asOrderHom q.2.2 i = 0 :=
      fun h ↦ absurd ((h 0).symm.trans (h₁' 0)) (by decide)
    by_cases hw : q.2.1 ∈ W'.obj m
    · exact (γ_mem q hw).trans ((app_end_one w'
        ((⟨q.2.1, hw⟩, q.1) : ((W' : SSet.{u}) ⊗ Δ[1]).obj m) h₁').trans (by rw [w'₁]; rfl))
    · exact ((if_neg h).trans (dif_neg hw)).trans ((app_end_one zc q.2.1 h₁').trans
        (by rw [zc₁]))
  let g : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}) ⟶ P :=
    { app := fun m ↦ ↾fun q ↦ γ q.1
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
        obtain ⟨⟨s, w, e⟩, hq⟩ := q
        let q' : (Δ[1] ⊗ Y : SSet.{u}).obj m' :=
          ((Δ[1] : SSet.{u}).map θ s, W.map θ w, (Δ[1] : SSet.{u}).map θ e)
        let q₀ : (Δ[1] ⊗ Y : SSet.{u}).obj m := (s, w, e)
        show γ q' = P.map θ (γ q₀)
        rcases hq with ⟨-, ⟨-, he⟩ | ⟨hw, -⟩⟩ | ⟨hs, -⟩
        · rcases (mem_boundary_one_iff e).1 he with he | he
          · rw [γ_zero q' fun i ↦ he (θ.unop.toOrderHom i), γ_zero q₀ he]
            exact map_app_pair (c ≫ j) θ w s
          · rw [γ_end q' fun i ↦ he (θ.unop.toOrderHom i), γ_end q₀ he]
            exact NatTrans.naturality_apply (z ≫ tgt j t ≫ t) θ w
        · have hw' : W.map θ w ∈ W'.obj m' := W'.map θ hw
          rw [γ_mem q' hw', γ_mem q₀ hw]
          exact map_app_cylinder W' w' θ w hw hw' s e
        · obtain rfl : s = stdSimplex.const 1 1 m :=
            Canon.RelativeExtension.eq_of_mem_horn_last hs
          rw [γ_one q' fun _ ↦ rfl, γ_one q₀ fun _ ↦ rfl]
          exact map_app_pair (A := W) (B := Δ[1]) zc θ w e }
  have hA : ∀ y : Y _⦋0⦌, y ∈ A.obj (op ⦋0⦌) := fun y ↦
    Or.inl ⟨trivial, by rw [boundary_obj_eq_univ 0 1]; trivial⟩
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension hA g fun n b _ hb x _ _ hx ↦ by
    have hlast : stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) = 1 := by
      by_contra h
      refine hb (Or.inl ⟨trivial, (mem_boundary_one_iff b.2).2 (Or.inl fun i ↦ ?_)⟩)
      have h₀ : stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) = 0 :=
        by_contra fun h₀ ↦ h (Fin.eq_one_of_ne_zero _ h₀)
      exact Fin.le_zero_iff.1 (((stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)).trans h₀.le)
    have he : ∀ i, stdSimplex.asOrderHom x.1.2.2 i = 1 := fun i ↦ by
      rw [hx]
      exact hlast
    let v : W _⦋0⦌ := W.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b.1
    have hw : x.1.2.1 = W.σ 0 v := by
      refine (congrArg Prod.fst hx).trans ?_
      show W.map _ b.1 = W.map _ (W.map _ b.1)
      rw [← Functor.map_comp_apply]
      exact congrArg (fun θ ↦ W.map θ b.1) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))
    refine isEquivalenceEdge_of_edge_eq ?_ (isEquivalenceEdge_σ ((z ≫ tgt j t ≫ t).app _ v))
    show P.σ 0 _ = γ x.1
    rw [γ_end _ he, hw]
    exact (NatTrans.naturality_apply (z ≫ tgt j t ≫ t) _ _).symm
  have hφγ : ∀ {m} (q : (Δ[1] ⊗ Y : SSet.{u}).obj m)
      (_ : q ∈ (Subcomplex.unionProd Λ[1, 1] A).obj m), φ.app m q = γ q :=
    fun {m} q hq ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hφ m)
      (⟨q, hq⟩ : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}).obj m)
  let Zc : (W ⊗ Δ[1]) ⊗ Δ[1] ⟶ P :=
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ φ
  have Zc_app : ∀ {m} (w : W.obj m) (s e : (Δ[1] : SSet.{u}).obj m),
      ((s, w, e) : (Δ[1] ⊗ Y : SSet.{u}).obj m) ∈ (Subcomplex.unionProd Λ[1, 1] A).obj m →
        Zc.app m ((w, s), e) = γ (s, w, e) := fun w s e h ↦ hφγ _ h
  refine ⟨ofCyl c (fst _ _ ≫ z ≫ tgt j t) Zc ?_ ?_, hom_ext ?_ ?_ ?_, ofCyl_src _ _ _ _ _,
    ofCyl_tgt _ _ _ _ _, hom_ext ?_ ?_ ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    exact (Zc_app q.1 q.2 _ (Or.inl ⟨trivial, Or.inl ⟨trivial,
      (mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl)⟩⟩)).trans (γ_zero _ fun _ ↦ rfl)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    exact (Zc_app q.1 q.2 _ (Or.inl ⟨trivial, Or.inl ⟨trivial,
      (mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl)⟩⟩)).trans (γ_end _ fun _ ↦ rfl)
  · rw [Category.assoc, ofCyl_src, hc]
  · rw [Category.assoc, ofCyl_tgt, ι₁_fst_assoc]
  · rw [comp_whiskerRight_assoc, ofCyl_cyl]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    let s : (Δ[1] : SSet.{u}).obj m := (ι₁.app m q.1 : (W ⊗ Δ[1]).obj m).2
    have hs : s ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
      ((Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).map _ InfinityCat.hornOneVertex.2 :)
    exact (Zc_app q.1 s q.2 (Or.inr ⟨hs, trivial⟩)).trans (γ_one _ fun _ ↦ rfl)
  · rw [Category.assoc, ofCyl_src, hsrc]
  · rw [Category.assoc, ofCyl_tgt, htgt]
    rfl
  · rw [comp_whiskerRight_assoc, ofCyl_cyl]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    exact (Zc_app q.1.1.1 q.1.2 q.2 (Or.inl ⟨trivial, Or.inr ⟨q.1.1.2, trivial⟩⟩)).trans
      (γ_mem _ q.1.1.2)

/-- The arrows into a vertex form a right fibration over `C`. -/
theorem isRightFibration_src (t : (Δ[0] : SSet.{u}) ⟶ P) :
    IsRightFibration_o (src j t) := by
  intro n i hi
  refine ⟨fun {f τ} sq ↦ ?_⟩
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
  have hpush := horn_unionProd_le_preimage_hornPush.{u} hi
  let r : Δ[n + 1] ⟶ (Λ : SSet.{u}) := Subcomplex.lift (ι₁ ≫ hornPush i) (by
    rintro m - ⟨x, rfl⟩
    exact hpush m (Or.inl ⟨trivial, ((Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex).map _
      InfinityCat.hornOneVertex.2 :)⟩))
  let p : (Λ : SSet.{u}) ⊗ Δ[1] ⟶ (Λ : SSet.{u}) := Subcomplex.lift (Λ.ι ▷ Δ[1] ≫ hornPush i) (by
    rintro m - ⟨x, rfl⟩
    exact hpush m (Or.inr ⟨x.1.2, trivial⟩))
  obtain ⟨Z, -, hZc, -, hZ⟩ := exists_lift_src (j := j) (t := t) Λ (r ≫ f) (hornPush i ≫ τ)
    (by rw [Category.assoc, sq.w]; rfl) (p ≫ f)
    (by rw [← Category.assoc ι₁, ← Category.assoc Λ.ι]; rfl)
    (by rw [Category.assoc, sq.w]; rfl) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨⟨⟨ι₀ ≫ Z, ?_, ?_⟩⟩⟩
  · rw [← ι₀_comp_assoc, hZ, ← Category.assoc]
    refine Eq.trans (congrArg (· ≫ f) ((cancel_mono Λ.ι).1 ?_)) (Category.id_comp f)
    show ι₀ ≫ Λ.ι ▷ Δ[1] ≫ hornPush i = 𝟙 _ ≫ Λ.ι
    rw [ι₀_comp_assoc, ι₀_hornPush, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hZc, ← Category.assoc, ι₀_hornPush, Category.id_comp]

open coconeSpace_o in
/-- The fibre over a vertex of `C` is weakly equivalent to the base change along the slice under
it. -/
theorem isWeakEquivalence_fibreInclusion [Quasicategory C] (c : (Δ[0] : SSet.{u}) ⟶ C) :
    Canon.IsWeakEquivalence
      (baseChange.fibreInclusion (apex c) (constantCocone_apex c) (src j t)) := by
  let ω := apex c
  let E := baseChange.complex ω (src j t)
  let F := vertexFibre (src j t) c
  let incl := baseChange.fibreInclusion ω (constantCocone_apex c) (src j t)
  let co : (E : SSet.{u}) ⊗ Δ[1] ⟶ coconeSpace_o c := (E.ι ≫ snd _ _) ▷ Δ[1] ≫ contraction c
  obtain ⟨Z, hZ₁, hZc, -, -⟩ := exists_lift_src (j := j) (t := t)
    (⊥ : (E : SSet.{u}).Subcomplex) (E.ι ≫ fst _ _) (co ≫ ω)
    (by
      rw [← Category.assoc, ι₁_comp_assoc, ι₁_contraction, Category.comp_id]
      exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.symm)
    (fst _ _ ≫ (⊥ : (E : SSet.{u}).Subcomplex).ι ≫ E.ι ≫ fst _ _)
    (ι₁_fst_assoc _ _) (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.1.2.elim)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.1.2.elim)
  let H : (E : SSet.{u}) ⊗ Δ[1] ⟶ (E : SSet.{u}) := Subcomplex.lift (lift Z co) (by
    rintro m - ⟨z, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hZc m) z)
  have hH₁ : ι₁ ≫ H = 𝟙 _ := by
    rw [← cancel_mono E.ι, Category.assoc, Category.id_comp]
    show ι₁ ≫ lift Z co = E.ι
    rw [CartesianMonoidalCategory.comp_lift, hZ₁, ι₁_comp_assoc, ι₁_contraction, Category.comp_id]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hZ₀ : (ι₀ ≫ Z) ≫ src j t = toPt_o _ ≫ c := by
    rw [Category.assoc, hZc]
    show ι₀ ≫ (E.ι ≫ snd _ _) ▷ Δ[1] ≫ contraction c ≫ apex c = toPt_o _ ≫ c
    rw [ι₀_comp_assoc, reassoc_of% (ι₀_contraction c)]
    simp only [Category.assoc, constantCocone_apex]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let back : (E : SSet.{u}) ⟶ (F : SSet.{u}) := Subcomplex.lift (ι₀ ≫ Z) (by
    rintro m - ⟨z, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app hZ₀ m) z).symm⟩)
  have hback : back ≫ incl = ι₀ ≫ H := by
    rw [← cancel_mono E.ι]
    simp only [Category.assoc]
    refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
    show back ≫ toPt_o _ ≫ constantCocone c = ι₀ ≫ co
    rw [ι₀_comp_assoc, ι₀_contraction, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ constantCocone c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hstay : (incl ▷ Δ[1] ≫ Z) ≫ src j t = toPt_o _ ≫ c := by
    rw [Category.assoc, hZc]
    show (incl ≫ E.ι ≫ snd _ _) ▷ Δ[1] ≫ contraction c ≫ ω = toPt_o _ ≫ c
    rw [show incl ≫ E.ι ≫ snd _ _ = toPt_o _ ≫ constantCocone c from rfl, comp_whiskerRight_assoc,
      reassoc_of% constantCocone_contraction, constantCocone_apex,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc]
    exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let K : (F : SSet.{u}) ⊗ Δ[1] ⟶ (F : SSet.{u}) := Subcomplex.lift (incl ▷ Δ[1] ≫ Z) (by
    rintro m - ⟨z, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app hstay m) z).symm⟩)
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := back)
    (.of_homotopy K ?_ ?_) (.of_homotopy H hback.symm hH₁)
  · rw [← cancel_mono F.ι, Category.assoc]
    show ι₀ ≫ incl ▷ Δ[1] ≫ Z = _
    rw [ι₀_comp_assoc]
    rfl
  · rw [← cancel_mono F.ι, Category.assoc, Category.id_comp]
    show ι₁ ≫ incl ▷ Δ[1] ≫ Z = _
    rw [ι₁_comp_assoc, hZ₁]
    rfl

end

end arrowsInto

end SSet
