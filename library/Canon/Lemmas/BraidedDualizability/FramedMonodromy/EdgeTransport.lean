/-
An invertible edge between two closed cells carries monodromies at one to monodromies at the
other.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.EdgeMonodromy

/-!
# Transport of monodromy along an edge

An edge of cells between two closed cells with a reverse, the two round trips bounding triangles
with a degenerate side, gives an isomorphism of the images of the closed cells. A loop at the
first and a loop at the second that are opposite sides of a square on the edge have monodromies
that this isomorphism carries to each other.

## Main results

* `BraidedDualizability.FFT.exists_iso_map_homOfPath_comp`: the isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.FFT

variable (k : ℕ) {F B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- The first two corners of a triangle are the ends of its last side, the third is the second
end of its first side. -/
theorem corners_eq {X : SSet.{u}} (τ : Δ[2] ⟶ X) {γ γ' : Δ[1] ⟶ X}
    (h₂ : SSet.stdSimplex.δ 2 ≫ τ = γ) (h₀ : SSet.stdSimplex.δ 0 ≫ τ = γ') {a : Fin 3 → X _⦋0⦌}
    (e₀ : intervalVertex 0 ≫ γ = SSet.const (a 0)) (e₁ : intervalVertex 1 ≫ γ = SSet.const (a 1))
    (e₂ : intervalVertex 1 ≫ γ' = SSet.const (a 2)) (i : Fin 3) :
    τ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = a i := by
  have key : ∀ (j : Fin 3) (b : Fin 2) {g : Δ[1] ⟶ X} {x : X _⦋0⦌},
      SSet.stdSimplex.δ j ≫ τ = g → intervalVertex b ≫ g = SSet.const x →
        τ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (j.succAbove b)) = x :=
    fun j b g x hg hx => by
    subst hg
    have e := congrArg SSet.yonedaEquiv hx
    refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).symm.trans
      (((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans e).trans
        (SSet.yonedaEquiv_const _)))
    refine congrArg (τ.app (op ⦋0⦌)) ?_
    fin_cases j <;> fin_cases b <;> rfl
  fin_cases i
  exacts [key 2 0 h₂ e₀, key 2 1 h₂ e₁, key 0 1 h₀ e₂]

/-- Let `γ` be an edge of cells between two closed cells and `γ'` one back, such that both round
trips bound triangles with a degenerate side. After a map into a functor with Kan levels the
images of the two closed cells are isomorphic by an isomorphism that carries the monodromy of a
loop at the first to that of a loop at the second whenever the two are opposite sides of a square
whose other sides are `γ`. -/
theorem exists_iso_map_homOfPath_comp (α : F ⟶ B)
    (kB : ∀ (m : SegalGamma) M, SSet.KanComplex ((B.obj m).obj M))
    {e : (F.obj (0 : ℕ)).Obj} (P : Contraction (F.obj (0 : ℕ)) e)
    (hmono : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app M))
    {p p' : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p)
    (hp' : closedCells.HasUnitFaces k F (zeroIndex 1) p')
    {γ γ' : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))}
    (h₀ : intervalVertex 0 ≫ γ = SSet.const (objCell k p))
    (h₁ : intervalVertex 1 ≫ γ = SSet.const (objCell k p'))
    (h₀' : intervalVertex 0 ≫ γ' = SSet.const (objCell k p'))
    (h₁' : intervalVertex 1 ≫ γ' = SSet.const (objCell k p))
    {τ τ' : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))}
    (t₂ : SSet.stdSimplex.δ 2 ≫ τ = γ) (t₀ : SSet.stdSimplex.δ 0 ≫ τ = γ')
    (t₁ : SSet.stdSimplex.δ 1 ≫ τ = SSet.const (objCell k p))
    (t₂' : SSet.stdSimplex.δ 2 ≫ τ' = γ') (t₀' : SSet.stdSimplex.δ 0 ≫ τ' = γ)
    (t₁' : SSet.stdSimplex.δ 1 ≫ τ' = SSet.const (objCell k p')) :
    ∃ θ : hoCat.mk (objMap (closedCellsMap k α) (closedCells.ofCell k F _ p hp)) ≅
        hoCat.mk (objMap (closedCellsMap k α) (closedCells.ofCell k F _ p' hp')),
      ∀ (q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌)
        (hq : ∀ i, intervalVertex i ≫ q =
          SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ p hp)))
        (q' : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌)
        (hq' : ∀ i, intervalVertex i ≫ q' =
          SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ p' hp'))),
        (∃ σ σ' : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex)),
          SSet.stdSimplex.δ 2 ≫ σ = q ≫ closedCells.toCell k F _ ∧
          SSet.stdSimplex.δ 0 ≫ σ = γ ∧ SSet.stdSimplex.δ 2 ≫ σ' = γ ∧
          SSet.stdSimplex.δ 0 ≫ σ' = q' ≫ closedCells.toCell k F _ ∧
          SSet.stdSimplex.δ 1 ≫ σ = SSet.stdSimplex.δ 1 ≫ σ') →
        (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath q (hq 0) (hq 1)) ≫ θ.hom =
          θ.hom ≫ (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath q' (hq' 0) (hq' 1)) := by
  obtain ⟨r, hr, cr⟩ := exists_path_of_edge k hmono ![p, p'] (Fin.forall_fin_two.2 ⟨hp, hp'⟩) γ
    (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  obtain ⟨r', hr', cr'⟩ := exists_path_of_edge k hmono ![p', p] (Fin.forall_fin_two.2 ⟨hp', hp⟩) γ'
    (Fin.forall_fin_two.2 ⟨h₀', h₁'⟩)
  let x := closedCells.ofCell k F _ p hp
  let y := closedCells.ofCell k F _ p' hp'
  let H := (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath (x := x) (y := y) r (hr 0) (hr 1))
  let H' :=
    (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath (x := y) (y := x) r' (hr' 0) (hr' 1))
  have hc : ∀ z hz, SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ z hz)) ≫
      closedCells.toCell k F objIndex =
        (SSet.const (objCell k z) : Δ[1] ⟶ _) := fun z hz =>
    (SSet.const_comp _ _).trans (congrArg SSet.const (toCell_app_objZero_ofCell k z hz objIndex))
  have round : H ≫ H' = 𝟙 _ := by
    refine (map_homOfPath_comp_of_triangle k α kB P hmono (p := ![p, p', p])
      (fun i => by fin_cases i <;> assumption) τ
      (corners_eq τ t₂ t₀ (a := fun i => objCell k (![p, p', p] i)) h₀ h₁ h₁')
      (Fin.forall_fin_two.2 ⟨hr 0, hr 1⟩) (Fin.forall_fin_two.2 ⟨hr' 0, hr' 1⟩)
      (s := SSet.const ((closedCells k F).objZero x))
      (Fin.forall_fin_two.2 ⟨SSet.comp_const _ _, SSet.comp_const _ _⟩) (cr.trans t₂.symm)
      (cr'.trans t₀.symm) ((hc p hp).trans t₁.symm)).trans ?_
    exact (congrArg _ (homOfPath_const x (SSet.comp_const _ _) (SSet.comp_const _ _))).trans
      ((hoCat.map (closedCellsMap k α)).map_id _)
  have round' : H' ≫ H = 𝟙 _ := by
    refine (map_homOfPath_comp_of_triangle k α kB P hmono (p := ![p', p, p'])
      (fun i => by fin_cases i <;> assumption) τ'
      (corners_eq τ' t₂' t₀' (a := fun i => objCell k (![p', p, p'] i)) h₀' h₁' h₁)
      (Fin.forall_fin_two.2 ⟨hr' 0, hr' 1⟩) (Fin.forall_fin_two.2 ⟨hr 0, hr 1⟩)
      (s := SSet.const ((closedCells k F).objZero y))
      (Fin.forall_fin_two.2 ⟨SSet.comp_const _ _, SSet.comp_const _ _⟩) (cr'.trans t₂'.symm)
      (cr.trans t₀'.symm) ((hc p' hp').trans t₁'.symm)).trans ?_
    exact (congrArg _ (homOfPath_const y (SSet.comp_const _ _) (SSet.comp_const _ _))).trans
      ((hoCat.map (closedCellsMap k α)).map_id _)
  refine ⟨⟨H, H', round, round'⟩, fun q hq q' hq' ⟨σ, σ', s₂, s₀, s₂', s₀', s₁⟩ => ?_⟩
  have eq₀ : intervalVertex 0 ≫ q ≫ closedCells.toCell k F _ = SSet.const (objCell k p) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hq 0)).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (toCell_app_objZero_ofCell k p hp objIndex))))
  have eq₁ : intervalVertex 1 ≫ q ≫ closedCells.toCell k F _ = SSet.const (objCell k p) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hq 1)).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (toCell_app_objZero_ofCell k p hp objIndex))))
  have eq₁' : intervalVertex 1 ≫ q' ≫ closedCells.toCell k F _ = SSet.const (objCell k p') :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hq' 1)).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (toCell_app_objZero_ofCell k p' hp' objIndex))))
  have c := corners_eq σ s₂ s₀ (a := fun i => objCell k (![p, p, p'] i)) eq₀ eq₁ h₁
  have c' := corners_eq σ' s₂' s₀' (a := fun i => objCell k (![p, p', p'] i)) h₀ h₁ eq₁'
  obtain ⟨d, hd, cd⟩ := exists_path_of_edge k hmono ![p, p'] (Fin.forall_fin_two.2 ⟨hp, hp'⟩)
    (SSet.stdSimplex.δ 1 ≫ σ) fun i => (Category.assoc _ _ _).symm.trans
      (SSet.yonedaEquiv.injective (((SSet.yonedaEquiv_comp _ _).trans (by
        fin_cases i
        exacts [c 0, c 2])).trans (SSet.yonedaEquiv_const _).symm))
  refine (map_homOfPath_comp_of_triangle k α kB P hmono (p := ![p, p, p'])
    (fun i => by fin_cases i <;> assumption) σ c
    (Fin.forall_fin_two.2 ⟨hq 0, hq 1⟩) (Fin.forall_fin_two.2 ⟨hr 0, hr 1⟩)
    (Fin.forall_fin_two.2 ⟨hd 0, hd 1⟩) s₂.symm (cr.trans s₀.symm) cd).trans ?_
  exact (map_homOfPath_comp_of_triangle k α kB P hmono (p := ![p, p', p'])
    (fun i => by fin_cases i <;> assumption) σ' c'
    (Fin.forall_fin_two.2 ⟨hr 0, hr 1⟩) (Fin.forall_fin_two.2 ⟨hq' 0, hq' 1⟩)
    (Fin.forall_fin_two.2 ⟨hd 0, hd 1⟩) (cr.trans s₂'.symm) s₀'.symm (cd.trans s₁)).symm

end BraidedDualizability.FFT
