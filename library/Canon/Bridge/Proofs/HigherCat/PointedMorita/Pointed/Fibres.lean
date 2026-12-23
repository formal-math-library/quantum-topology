/-
Initial objects of the fibres of the cones under a vertex.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Cones
import Canon.InfinityCat.SymmetricMonoidal
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The fibres of the cones under a vertex over the nerve of a category

Let `q` be a map to the nerve of a category and let `z` be a vertex over an initial object.  The
cones under `z` over a vertex `s` of the nerve are the edges out of `z` over the unique arrow to
`s`; among these a coCartesian one is strongly initial.  The file also records that composites and
products of coCartesian fibrations are coCartesian fibrations.

## Main results

* `InfinityCat.isStronglyInitial_fibre_conesTail`
* `InfinityCat.IsCoCartesianFibration.comp`, `InfinityCat.IsCoCartesianFibration.piMap`,
  `InfinityCat.IsStronglyInitial.piMk`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X Y Z : SSet.{u}}

/-- A coCartesian edge whose image is coCartesian is coCartesian for the composite. -/
theorem IsCoCartesianEdge.comp {p : X ⟶ Y} {q : Y ⟶ Z} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (hpe : IsCoCartesianEdge q (p.app _ e)) :
    IsCoCartesianEdge (p ≫ q) e := fun n σ₀ τ hσ₀ he₀ => by
  obtain ⟨τ', h₁, h₂⟩ := hpe n (σ₀ ≫ p) τ (by rw [Category.assoc, hσ₀])
    (congrArg (fun y => p.app _ y) he₀)
  obtain ⟨σ, h₃, h₄⟩ := he n σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, by rw [← Category.assoc, h₄, h₂]⟩

/-- A composite of coCartesian fibrations is a coCartesian fibration. -/
theorem IsCoCartesianFibration.comp {p : X ⟶ Y} {q : Y ⟶ Z} (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) : IsCoCartesianFibration (p ≫ q) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ hp.1.mem hq.1.mem⟩, fun x f hf => ?_⟩
  obtain ⟨e₁, he₁, hqe₁, hco₁⟩ := hq.2 (p.app _ x) f hf
  obtain ⟨e, he, hpe, hco⟩ := hp.2 x e₁ he₁
  exact ⟨e, he, (congrArg (fun y => q.app _ y) hpe).trans hqe₁, hco.comp (hpe ▸ hco₁)⟩

section Pi

variable {ι : Type} {A B : ι → SSet.{u}} {φ : ∀ i, A i ⟶ B i}

/-- An edge of a product is coCartesian if all its components are. -/
theorem IsCoCartesianEdge.piMap {e : (∏ᶜ A : SSet.{u}) _⦋1⦌}
    (he : ∀ i, IsCoCartesianEdge (φ i) ((Pi.π A i).app _ e)) :
    IsCoCartesianEdge (Limits.Pi.map φ) e := fun n σ₀ τ hσ₀ he₀ => by
  choose σ hσ hσp using fun i => he i n (σ₀ ≫ Pi.π A i) (τ ≫ Pi.π B i)
    (by rw [← reassoc_of% hσ₀, Category.assoc, Limits.Pi.map_π])
    (congrArg (fun y => (Pi.π A i).app _ y) he₀)
  exact ⟨Pi.lift σ, Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, hσ],
    Pi.hom_ext _ _ fun i => by rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, hσp]⟩

/-- A product of coCartesian fibrations is a coCartesian fibration. -/
theorem IsCoCartesianFibration.piMap (h : ∀ i, IsCoCartesianFibration (φ i)) :
    IsCoCartesianFibration (Limits.Pi.map φ) := by
  refine ⟨⟨fun _ _ f hf => ⟨fun {a b} sq => ?_⟩⟩, fun x g hg => ?_⟩
  · have H : ∀ i, ∃ l, f ≫ l = a ≫ Pi.π A i ∧ l ≫ φ i = b ≫ Pi.π B i := fun i => by
      have := (h i).1.mem f hf
      have sq' : CommSq (a ≫ Pi.π A i) f (φ i) (b ≫ Pi.π B i) :=
        ⟨by rw [← reassoc_of% sq.w, Category.assoc, Limits.Pi.map_π]⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
    choose l h₁ h₂ using H
    exact ⟨⟨⟨Pi.lift l, Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, h₁],
      Pi.hom_ext _ _ fun i => by rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, h₂]⟩⟩⟩
  · have hw : ∀ i, (B i).δ 1 ((Pi.π B i).app _ g) = (φ i).app _ ((Pi.π A i).app _ x) := fun i =>
      (δ_naturality_apply (Pi.π B i) 1 g).symm.trans
        ((congrArg (fun y => (Pi.π B i).app _ y) hg).trans
        (congrArg (fun ψ : (∏ᶜ A : SSet.{u}) ⟶ B i => ψ.app _ x) (Limits.Pi.map_π φ i)))
    choose e he₁ he₂ he₃ using fun i => (h i).2 _ _ (hw i)
    let E : Δ[1] ⟶ ∏ᶜ A := Pi.lift fun i => SSet.yonedaEquiv.symm (e i)
    have hE : ∀ i, (Pi.π A i).app _ (SSet.yonedaEquiv E) = e i := fun i => by
      rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
    refine ⟨SSet.yonedaEquiv E, ?_, ?_, IsCoCartesianEdge.piMap fun i => (hE i).symm ▸ he₃ i⟩
    · refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i => ?_)
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, δ_naturality_apply, hE, he₁]
    · refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i => ?_)
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      refine congrArg SSet.yonedaEquiv.symm ?_
      refine Eq.trans ?_ (he₂ i)
      refine Eq.trans ?_ (congrArg (fun y => (φ i).app _ y) (hE i))
      exact congrArg (fun ψ : (∏ᶜ A : SSet.{u}) ⟶ B i => ψ.app _ (SSet.yonedaEquiv E))
        (Limits.Pi.map_π φ i)

/-- A vertex of a product is strongly initial if all its components are. -/
theorem IsStronglyInitial.piMk {x : (∏ᶜ A : SSet.{u}) _⦋0⦌}
    (hx : ∀ i, IsStronglyInitial ((Pi.π A i).app _ x)) : IsStronglyInitial x := fun n σ hσ => by
  choose τ hτ using fun i => hx i n (σ ≫ Pi.π A i) (congrArg (fun y => (Pi.π A i).app _ y) hσ)
  exact ⟨Pi.lift τ, Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, hτ]⟩

end Pi

variable {D : Type u} [Category.{0} D]

/-- Two simplices of the nerve of a category whose first vertex is an object with at most one
arrow to each object agree if their faces opposite to that vertex do. -/
theorem nerve_ext_of_subsingleton {k : ℕ} {x y : (nerve D) _⦋k + 1⦌} {c : (nerve D) _⦋0⦌}
    (hc : ∀ d, Subsingleton ((c : ComposableArrows D 0).obj 0 ⟶ d))
    (hx : (nerve D).map (apexHom k).op x = c) (hy : (nerve D).map (apexHom k).op y = c)
    (h : (nerve D).δ 0 x = (nerve D).δ 0 y) : x = y := by
  have h₀ : (x : ComposableArrows D (k + 1)).obj' 0 = (c : ComposableArrows D 0).obj 0 :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0) hx
  have h₀' : (y : ComposableArrows D (k + 1)).obj' 0 = (c : ComposableArrows D 0).obj 0 :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0) hy
  refine ComposableArrows.ext_succ (h₀.trans h₀'.symm) h ?_
  have := hc ((x : ComposableArrows D (k + 1)).obj 1)
  exact (cancel_epi (eqToHom h₀.symm)).1 (Subsingleton.elim _ _)

/-- Over the nerve of a category, an edge out of a vertex over an object with at most one arrow to
each object, coCartesian, is strongly initial among the cones under that vertex over its end. -/
theorem isStronglyInitial_fibre_conesTail {q : X ⟶ nerve D} {z : X _⦋0⦌}
    (hz : ∀ d, Subsingleton ((q.app _ z : ComposableArrows D 0).obj 0 ⟶ d)) {s : (nerve D) _⦋0⦌}
    (a : (fibre (conesTail z ≫ q) s : SSet.{u}) _⦋0⦌) (ha : IsCoCartesianEdge q a.1.1) :
    IsStronglyInitial a := by
  intro k σ hσ
  let f := σ ≫ (fibre (conesTail z ≫ q) s).ι
  have hf : f ≫ conesTail z ≫ q = const s := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  let g : Fin (k + 2) → X _⦋k + 1⦌ := fun i => (SSet.yonedaEquiv (boundary.ι i ≫ f)).1
  let F : ∀ (j : Fin (k + 3)) (_ : j ≠ 0), Δ[k + 1] ⟶ X := fun j hj =>
    SSet.yonedaEquiv.symm (g (j.pred hj))
  have hg : ∀ i, X.map (apexHom k).op (g i) = z := fun i =>
    (SSet.yonedaEquiv (boundary.ι i ≫ f)).2
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    refine SSet.yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hl
    have hii : i < i' := Fin.succ_lt_succ_iff.1 hjl
    simp only [F, Fin.pred_succ, Equiv.apply_symm_apply]
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hii)
    obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hii)
    obtain _ | k := k
    · obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      have h1 : apexHom 0 = SimplexCategory.δ (1 : Fin 2) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c; rfl))
      have h2 : ∀ c, X.δ (1 : Fin 2) (g c) = z := fun c =>
        (congrArg (fun φ => X.map (Quiver.Hom.op φ) (g c)) h1.symm).trans (hg c)
      exact (h2 _).trans (h2 _).symm
    · have he : stdSimplex.δ l ≫ boundary.ι i.castSucc =
          stdSimplex.δ i ≫ boundary.ι.{u} l.succ := by
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
          boundary.ι_ι]
        exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hii)).symm
      have hd : ∀ (a : Fin (k + 2)) (c : Fin (k + 3)),
          X.δ a.succ (g c) = (SSet.yonedaEquiv (stdSimplex.δ a ≫ boundary.ι c ≫ f)).1 :=
        fun a c => ((congrArg Subtype.val (stdSimplex.yonedaEquiv_δ_comp _ a)).trans
          (decalage_δ a _)).symm
      refine (hd l i.castSucc).trans (Eq.trans ?_ (hd i l.succ).symm)
      rw [← Category.assoc, he, Category.assoc]
  -- the base simplex
  let φ : ⦋k + 2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun _ => 1
      monotone' := fun i j h => by
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i => induction j using Fin.cases with
          | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
          | succ j => exact le_rfl }
  let v : (nerve D) _⦋k + 2⦌ := (nerve D).map φ.op (q.app _ a.1.1)
  have hav : (nerve D).map (apexHom 0).op (q.app _ a.1.1) = q.app _ z :=
    ((NatTrans.naturality_apply q _ _).symm).trans (congrArg (fun y => q.app _ y) a.1.2)
  have has : (nerve D).δ 0 (q.app _ a.1.1) = s := by
    refine (δ_naturality_apply q 0 a.1.1).symm.trans ?_
    exact (vertex_mem_fibre_iff (conesTail z ≫ q) s a.1).1 a.2
  have hgq : ∀ i, (nerve D).δ i.succ v = q.app _ (g i) := fun i => by
    refine nerve_ext_of_subsingleton (c := q.app _ z) hz ?_
      (((NatTrans.naturality_apply q _ _).symm).trans (congrArg (fun y => q.app _ y) (hg i))) ?_
    · change (nerve D).map _ ((nerve D).map _ ((nerve D).map _ _)) = _
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      refine Eq.trans ?_ hav
      refine congrArg (fun ψ : ⦋0⦌ ⟶ ⦋1⦌ => (nerve D).map ψ.op (q.app _ a.1.1)) ?_
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => ?_))
      exact (congrArg (Fin.cases (motive := fun _ => Fin 2) 0 fun _ => 1)
        (Fin.succ_succAbove_zero i))
    · change (nerve D).map _ ((nerve D).map _ ((nerve D).map _ _)) = _
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have e₁ : (SimplexCategory.δ 0 : ⦋k⦌ ⟶ ⦋k + 1⦌) ≫ SimplexCategory.δ i.succ ≫ φ =
          SimplexCategory.const _ _ 0 ≫ (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) := by
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => ?_))
        exact congrArg (Fin.cases (motive := fun _ => Fin 2) 0 fun _ => 1)
          (Fin.succ_succAbove_succ i c)
      rw [Category.assoc, e₁, op_comp, Functor.map_comp_apply]
      refine (congrArg (fun y => (nerve D).map _ y) has).trans ?_
      refine Eq.trans ?_ (δ_naturality_apply q 0 (g i))
      exact (congrArg (fun ψ : (∂Δ[k + 1] : SSet.{u}) ⟶ nerve D =>
        SSet.yonedaEquiv (boundary.ι i ≫ ψ)) hf).symm
  have hcomm : hF.desc ≫ q = Λ[k + 2, 0].ι ≫ SSet.yonedaEquiv.symm v := by
    refine horn.hom_ext' fun j hj => ?_
    rw [← Category.assoc, horn.IsCompatible.ι_desc, horn.ι_ι_assoc]
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [F, Fin.pred_succ]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm (hgq i).symm).trans
        (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
  have hedge : hF.desc.app _ (hornInitialEdge k) = a.1.1 := by
    have hlast : (Fin.last (k + 2)) ≠ 0 := by simp [Fin.ext_iff]
    have h0 : hornInitialEdge.{u} k = (Λ[k + 2, 0] : SSet.{u}).map (coneEdgeHom (n := k) 0).op
        (horn.face (0 : Fin (k + 3)) (Fin.last (k + 2)) hlast) := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => ?_))
      fin_cases c
      · exact (Fin.succAbove_of_castSucc_lt (Fin.last (k + 2)) 0 (by simp [Fin.lt_def])).symm
      · exact (Fin.succAbove_of_castSucc_lt (Fin.last (k + 2)) 1 (by simp [Fin.lt_def])).symm
    have h1 : (hF.desc.app _ (horn.face (0 : Fin (k + 3)) (Fin.last (k + 2)) hlast)) =
        g (Fin.last (k + 1)) := by
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, horn.IsCompatible.ι_desc]
      exact (Equiv.apply_symm_apply _ _).trans (congrArg g (Fin.ext rfl))
    rw [h0, NatTrans.naturality_apply, h1]
    have h2 : f.app _ (boundaryVertex k 0) = a.1 := congrArg Subtype.val hσ
    refine Eq.trans ?_ (congrArg Subtype.val h2)
    have h3 : boundaryVertex.{u} k 0 = (∂Δ[k + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op
        (SSet.yonedaEquiv (boundary.ι (Fin.last (k + 1)))) := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => ?_))
      exact (Fin.succAbove_of_castSucc_lt (Fin.last (k + 1)) 0 (by simp [Fin.lt_def])).symm
    rw [h3, NatTrans.naturality_apply]
    refine Eq.trans ?_ (congrArg (fun y => ((conesFrom z : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op y).1) (SSet.yonedaEquiv_comp _ _))
    exact congrArg (fun ψ : ⦋1⦌ ⟶ ⦋k + 1⦌ => X.map ψ.op (g (Fin.last (k + 1))))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c <;> rfl)))
  obtain ⟨ρ, hρ, hρq⟩ := ha k hF.desc (SSet.yonedaEquiv.symm v) hcomm hedge
  let y : X _⦋k + 2⦌ := SSet.yonedaEquiv ρ
  have hy' : ∀ i : Fin (k + 2), X.δ i.succ y = g i := fun i => by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← horn.ι_ι_assoc 0 i.succ (Fin.succ_ne_zero i), hρ, horn.IsCompatible.ι_desc]
    simp only [F, Fin.pred_succ]
  let w : (decalage X) _⦋k + 1⦌ := y
  have hw : w ∈ (conesFrom z).obj _ := by
    refine Eq.trans ?_ (hg 0)
    show X.map (apexHom (k + 1)).op y = X.map (apexHom k).op (g 0)
    rw [← hy' 0]
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ _)
    exact congrArg (fun ψ : ⦋0⦌ ⟶ ⦋k + 2⦌ => X.map ψ.op y) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => (Fin.succ_succAbove_zero (0 : Fin (k + 2))).symm)))
  let l : Δ[k + 1] ⟶ (conesFrom z : SSet.{u}) := SSet.yonedaEquiv.symm ⟨w, hw⟩
  have hl : l ≫ conesTail z ≫ q = const s := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg (fun y => (conesTail z ≫ q).app _ y) (Equiv.apply_symm_apply _ _)).trans ?_
    change q.app _ (X.δ 0 y) = _
    rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, hρq, Equiv.apply_symm_apply]
    change (nerve D).map _ ((nerve D).map φ.op _) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    have e₁ : (SimplexCategory.δ 0 : ⦋k + 1⦌ ⟶ ⦋k + 2⦌) ≫ φ =
        SimplexCategory.const _ _ 0 ≫ (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    rw [e₁, op_comp, Functor.map_comp_apply]
    exact congrArg (fun y => (nerve D).map _ y) has
  refine ⟨Subcomplex.lift l (range_le_fibre _ _ _ hl), ?_⟩
  rw [← cancel_mono (fibre (conesTail z ≫ q) s).ι, Category.assoc, Subcomplex.lift_ι]
  refine boundary.hom_ext fun i => ?_
  rw [boundary.ι_ι_assoc]
  refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ?_
  refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (Subtype.ext ?_))
  exact (decalage_δ i w).trans (hy' i)

end InfinityCat
