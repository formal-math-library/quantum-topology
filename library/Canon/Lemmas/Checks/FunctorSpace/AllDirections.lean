/-
A complete n-fold Segal space is complete in every direction at every index.
-/
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.TwoFold.Composite

/-!
# Completeness in every direction

The completeness condition of an n-fold Segal space in a direction fixes the later indices at `0`.
It then holds at all later indices: an arrow that is invertible in one direction is invertible in
every later direction too, so completeness in the later direction makes it an identity.

## Main results

* `Checks.FunctorSpace.isInvertible_obj_of_row`: arrows invertible in the first of two directions
  are invertible in the second.
* `Checks.FunctorSpace.isCompleteSegalSpace_row`: the step from one index to all.
* `Checks.FunctorSpace.isCompleteSegalSpace_slice`: a complete n-fold Segal space is complete in
  every direction at every index.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace Checks.FunctorSpace

section Lift

variable {W' A' B' Z' W A B Z : SSet.{u}} [SSet.KanComplex A'] [SSet.KanComplex B']
  [SSet.KanComplex Z'] [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex Z]
  {a' : W' ⟶ A'} {b' : W' ⟶ B'} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'} {a : W ⟶ A} {b : W ⟶ B}
  {f : A ⟶ Z} {g : B ⟶ Z}

/-- Let a homotopy pullback square of Kan complexes map to another one by a weak equivalence on the
base.  A vertex of the second total space, whose two images are the images of vertices `x` and `y`,
is up to paths the image of a vertex with the images `x` and `y`. -/
theorem exists_vertex_of_isHomotopyPullback (h' : IsHomotopyPullback a' b' f' g')
    (h : IsHomotopyPullback a b f g) {ω : W' ⟶ W} {φ : A' ⟶ A} {ψ : B' ⟶ B} {γ : Z' ⟶ Z}
    (hγ : IsWeakEquivalence γ) (ha : ω ≫ a = a' ≫ φ) (hb : ω ≫ b = b' ≫ ψ)
    (hf : f' ≫ γ = φ ≫ f) (hg : g' ≫ γ = ψ ≫ g) {t : W _⦋0⦌} {x : A' _⦋0⦌} {y : B' _⦋0⦌}
    (hx : φ.app (op ⦋0⦌) x = a.app (op ⦋0⦌) t) (hy : ψ.app (op ⦋0⦌) y = b.app (op ⦋0⦌) t) :
    ∃ s : W' _⦋0⦌, SSet.π₀.mk (a'.app (op ⦋0⦌) s) = SSet.π₀.mk x ∧
      SSet.π₀.mk (b'.app (op ⦋0⦌) s) = SSet.π₀.mk y ∧
      SSet.π₀.mk (ω.app (op ⦋0⦌) s) = SSet.π₀.mk t := by
  have := kanComplex_stdSimplex_zero.{u}
  let cx : Δ[0] ⟶ A' := SSet.const x
  let cy : Δ[0] ⟶ B' := SSet.const y
  -- the paths between the images of `x` and `y` in the two bases
  have e₁ : (cx ≫ f') ≫ γ = 𝟙 _ ≫ cx ≫ φ ≫ f := by rw [Category.assoc, hf, Category.id_comp]
  have e₂ : (cy ≫ g') ≫ γ = 𝟙 _ ≫ cy ≫ ψ ≫ g := by rw [Category.assoc, hg, Category.id_comp]
  have hμ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hγ e₁ e₂
  have hcx : cx ≫ φ = SSet.const t ≫ a := by rw [SSet.const_comp, SSet.const_comp, hx]
  have hcy : cy ≫ ψ = SSet.const t ≫ b := by rw [SSet.const_comp, SSet.const_comp, hy]
  have hw : 𝟙 Δ[0] ≫ cx ≫ φ ≫ f = 𝟙 Δ[0] ≫ cy ≫ ψ ≫ g := by
    rw [reassoc_of% hcx, reassoc_of% hcy, h.w]
  obtain ⟨c, hc⟩ := hμ.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift hw)))
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
  -- the vertex over `x`, `y` and the path
  let ν' : hoPullback (cx ≫ f') (cy ≫ g') ⟶ hoPullback f' g' :=
    hoPullback.map cx cy (𝟙 Z') (Category.comp_id _) (Category.comp_id _)
  let ν : hoPullback (cx ≫ φ ≫ f) (cy ≫ ψ ≫ g) ⟶ hoPullback f g :=
    hoPullback.map (cx ≫ φ) (cy ≫ ψ) (𝟙 Z) ((Category.comp_id _).trans (Category.assoc _ _ _).symm)
      ((Category.comp_id _).trans (Category.assoc _ _ _).symm)
  obtain ⟨s, hs⟩ := h'.isWeakEquivalence_lift.bijective_mapπ₀.2
    (SSet.π₀.mk (ν'.app (op ⦋0⦌) q))
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs hc
  have hpt : ∀ {K : SSet.{u}} (v : K _⦋0⦌) (r : (Δ[0] : SSet.{u}) _⦋0⦌),
      (SSet.const v : Δ[0] ⟶ K).app (op ⦋0⦌) r = v := fun {K} v r => by
    have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.hom_zero_zero _
    change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [e, op_id, K.map_id_apply]
  have hq : ν.app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift hw)) =
      (hoPullback.lift h.w).app (op ⦋0⦌) t := by
    have e : hoPullback.lift hw ≫ ν = SSet.const t ≫ hoPullback.lift h.w := by
      rw [hoPullback.lift_map, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ hcx hcy
    rw [← SSet.yonedaEquiv_comp, e, SSet.const_comp, SSet.yonedaEquiv_const]
  refine ⟨s, ?_, ?_, h.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_⟩
  · have e := congrArg (SSet.mapπ₀ (hoPullback.fst f' g')) hs
    simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hoPullback.lift_fst, ν',
      hoPullback.map_fst] at e
    exact e.trans (congrArg SSet.π₀.mk (hpt x ((hoPullback.fst _ _).app (op ⦋0⦌) q)))
  · have e := congrArg (SSet.mapπ₀ (hoPullback.snd f' g')) hs
    simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hoPullback.lift_snd, ν',
      hoPullback.map_snd] at e
    exact e.trans (congrArg SSet.π₀.mk (hpt y ((hoPullback.snd _ _).app (op ⦋0⦌) q)))
  · have e₃ := congrArg (SSet.mapπ₀ (hoPullback.map φ ψ γ hf hg)) hs
    have e₄ := congrArg (SSet.mapπ₀ ν) hc
    simp only [SSet.mapπ₀_mk] at e₃ e₄ ⊢
    rw [hq] at e₄
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (e₃.trans ((congrArg SSet.π₀.mk ?_).trans e₄))
    · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hoPullback.comp_lift,
        hoPullback.lift_map]
      exact congrArg (fun η : W' ⟶ hoPullback f g => η.app (op ⦋0⦌) s)
        (hoPullback.lift_congr _ ha hb)
    · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hoPullback.map_comp,
        hoPullback.map_comp]
      exact congrArg (fun η : _ ⟶ hoPullback f g => η.app (op ⦋0⦌) q) (hoPullback.map_congr _ _
        (Category.id_comp _).symm (Category.id_comp _).symm
        ((Category.id_comp _).trans (Category.comp_id _).symm))

end Lift

/-- An invertible arrow is, up to paths, the first side of a triangle whose long side is an
identity. -/
theorem exists_triangle_of_isInvertible {Y : SimplicialObject SSet.{u}} {e : (Y _⦋1⦌) _⦋0⦌}
    (he : IsInvertible Y e) : ∃ (t : (Y _⦋2⦌) _⦋0⦌) (x : (Y _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk ((Y.δ 2).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
        SSet.π₀.mk ((Y.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((Y.σ 0).app (op ⦋0⦌) x) := by
  obtain ⟨⟨g, t, h₁, -, h₂⟩, -⟩ := he
  refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) t, edgeSource Y e, ?_, ?_⟩
  · refine Eq.trans (congrArg SSet.π₀.mk ?_)
      ((congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h₁).trans (mapSpace.mapπ₀_fst_point e rfl rfl))
    exact (congrArg (fun η : hoPullback _ _ ⟶ Y _⦋1⦌ => η.app (op ⦋0⦌) t)
      (hoPullback.map_fst _ _ _ _ _)).symm
  · refine Eq.trans (congrArg SSet.π₀.mk ?_)
      ((congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h₂).trans ?_)
    · exact (congrArg (fun η : hoPullback _ _ ⟶ Y _⦋1⦌ => η.app (op ⦋0⦌) t)
        (hoPullback.map_fst _ _ _ _ _)).symm
    · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)))

section Plane

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

/-- The simplicial space of the levels of a simplicial object in simplicial spaces, at a fixed
simplex `b` of the second direction. -/
abbrev row (W : SimplicialObject (SimplicialObject SSet.{u})) (b : ℕ) : SimplicialObject SSet.{u} :=
  W ⋙ (evaluation _ _).obj (op ⦋b⦌)

/-- **Arrows invertible in the first direction are invertible in the second.** -/
theorem isInvertible_obj_of_row (hrow : ∀ b, IsSegalSpace (row W b))
    (hcol : ∀ a : ℕ, IsSegalSpace (W.obj (op ⦋a⦌))) (h0 : IsCompleteSegalSpace (row W 0))
    (hg : ∀ {b c : SimplexCategory} (f : b ⟶ c), IsWeakEquivalence ((W.obj (op ⦋0⦌)).map f.op))
    {α : ((row W 1) _⦋1⦌) _⦋0⦌} (hα : IsInvertible (row W 1) α) :
    IsInvertible (W.obj (op ⦋1⦌)) α := by
  obtain ⟨T, x, h₂, h₁⟩ := exists_triangle_of_isInvertible hα
  -- the short sides of the triangle are invertible
  have i₂ := (isInvertible_congr_of_π₀_mk_eq (hrow 1).1 h₂).2 hα
  have i₀ := isInvertible_δ_zero_of_triangle (hrow 1) T i₂
    ((isInvertible_congr_of_π₀_mk_eq (hrow 1).1 h₁).2 (isInvertible_degenerate _ x))
  -- the maps in the two directions commute
  have nat : ∀ {a a' b b' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b)
      (s : ((W.obj (op a)).obj (op b)) _⦋0⦌),
      ((W.map f.op).app (op b')).app (op ⦋0⦌) (((W.obj (op a)).map g.op).app (op ⦋0⦌) s) =
        ((W.obj (op a')).map g.op).app (op ⦋0⦌) (((W.map f.op).app (op b)).app (op ⦋0⦌) s) :=
    fun {a a' b b'} f g s => congrArg
      (fun η : (W.obj (op a)).obj (op b) ⟶ (W.obj (op a')).obj (op b') => η.app (op ⦋0⦌) s)
      ((W.map f.op).naturality g.op)
  have comp : ∀ {a b b' b'' : SimplexCategory} (f : b'' ⟶ b') (g : b' ⟶ b)
      (s : ((W.obj (op a)).obj (op b)) _⦋0⦌),
      ((W.obj (op a)).map f.op).app (op ⦋0⦌) (((W.obj (op a)).map g.op).app (op ⦋0⦌) s) =
        ((W.obj (op a)).map (f ≫ g).op).app (op ⦋0⦌) s := fun {a b b' b''} f g s => congrArg
      (fun η : (W.obj (op a)).obj (op b) ⟶ (W.obj (op a)).obj (op b'') => η.app (op ⦋0⦌) s)
      ((W.obj (op a)).map_comp g.op f.op).symm
  have retr : ∀ {a b b' : SimplexCategory} (f : b ⟶ b') (g : b' ⟶ b), f ≫ g = 𝟙 b →
      ∀ s : ((W.obj (op a)).obj (op b)) _⦋0⦌,
      ((W.obj (op a)).map f.op).app (op ⦋0⦌) (((W.obj (op a)).map g.op).app (op ⦋0⦌) s) = s :=
    fun {a b b'} f g h s => by rw [comp, h, op_id, CategoryTheory.Functor.map_id]; rfl
  have cls : ∀ {a a' b b' : SimplexCategory} (η : (W.obj (op a)).obj (op b) ⟶
      (W.obj (op a')).obj (op b')) {s t : ((W.obj (op a)).obj (op b)) _⦋0⦌},
      SSet.π₀.mk s = SSet.π₀.mk t →
      SSet.π₀.mk (η.app (op ⦋0⦌) s) = SSet.π₀.mk (η.app (op ⦋0⦌) t) :=
    fun η _ _ h => congrArg (SSet.mapπ₀ η) h
  have key : ∀ (σ σ' : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) (ε : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌)
      (c : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌), SimplexCategory.δ 1 ≫ σ = 𝟙 _ →
      SimplexCategory.δ 1 ≫ σ' = 𝟙 _ → ε ≫ σ = 𝟙 _ → ε ≫ σ' = SimplexCategory.σ 0 ≫ c →
      ∃ τ : ((W.obj (op ⦋1⦌)) _⦋2⦌) _⦋0⦌,
        IsInvertible (W.obj (op ⦋1⦌)) (((W.obj (op ⦋1⦌)).δ 1).app (op ⦋0⦌) τ) ∧
        SSet.π₀.mk (((W.obj (op ⦋1⦌)).map ε.op).app (op ⦋0⦌) τ) = SSet.π₀.mk α := by
    intro σ σ' ε c hσ hσ' hε hε'
    have := (hrow 2).1 0
    have := (hrow 2).1 1
    have := (hrow 1).1 0
    have := (hrow 1).1 1
    obtain ⟨S, s₁, s₂, s₃⟩ := exists_vertex_of_isHomotopyPullback
      (SegalComposition.isHomotopyPullback_face (hrow 2))
      (SegalComposition.isHomotopyPullback_face (hrow 1))
      (ω := (W.obj (op ⦋2⦌)).map (SimplexCategory.δ 1).op)
      (φ := (W.obj (op ⦋1⦌)).map (SimplexCategory.δ 1).op)
      (ψ := (W.obj (op ⦋1⦌)).map (SimplexCategory.δ 1).op)
      (γ := (W.obj (op ⦋0⦌)).map (SimplexCategory.δ 1).op) (hg _)
      ((W.map (SimplexCategory.δ 2).op).naturality _)
      ((W.map (SimplexCategory.δ 0).op).naturality _)
      ((W.map (SimplexCategory.δ 0).op).naturality _).symm
      ((W.map (SimplexCategory.δ 1).op).naturality _).symm
      (t := T)
      (x := ((W.obj (op ⦋1⦌)).map σ.op).app (op ⦋0⦌) (((row W 1).δ 2).app (op ⦋0⦌) T))
      (y := ((W.obj (op ⦋1⦌)).map σ'.op).app (op ⦋0⦌) (((row W 1).δ 0).app (op ⦋0⦌) T))
      (retr _ _ hσ _) (retr _ _ hσ' _)
    refine ⟨((row W 2).δ 1).app (op ⦋0⦌) S, ?_, ?_⟩
    · -- the long side is an identity up to paths
      obtain ⟨z, hz⟩ := (hg (SimplexCategory.σ 0)).bijective_mapπ₀.2 (SSet.π₀.mk x)
      obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
      refine (isInvertible_congr_of_π₀_mk_eq (hcol 1).1 ?_).1 (isInvertible_degenerate _
        (((W.map (SimplexCategory.σ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) z))
      exact (congrArg SSet.π₀.mk (nat (SimplexCategory.σ 0) (SimplexCategory.σ 0) z).symm).trans
        ((cls ((row W 1).σ 0) hz).trans (h₁.symm.trans ((cls ((row W 1).δ 1) s₃).symm.trans
          (congrArg SSet.π₀.mk (nat (SimplexCategory.δ 1) (SimplexCategory.δ 1) S)))))
    · -- the other side is the long side of a triangle with an identity up to paths as second side
      obtain ⟨w, hw⟩ := exists_π₀_mk_σ_eq h0
        (i₀.map (Functor.whiskerLeft W ((evaluation _ SSet.{u}).map c.op)))
      have e₀ : SSet.π₀.mk (((row W 1).δ 0).app (op ⦋0⦌)
          (((W.obj (op ⦋2⦌)).map ε.op).app (op ⦋0⦌) S)) = SSet.π₀.mk (((row W 1).σ 0).app (op ⦋0⦌)
            (((W.obj (op ⦋0⦌)).map (SimplexCategory.σ 0).op).app (op ⦋0⦌) w)) := by
        refine (congrArg SSet.π₀.mk (nat (SimplexCategory.δ 0) ε S)).trans
          ((cls ((W.obj (op ⦋1⦌)).map ε.op) s₂).trans ?_)
        rw [comp, hε', ← comp]
        exact (cls ((W.obj (op ⦋1⦌)).map (SimplexCategory.σ 0).op) hw).symm.trans
          (congrArg SSet.π₀.mk (nat (SimplexCategory.σ 0) (SimplexCategory.σ 0) w).symm)
      have e₁ := π₀_mk_δ_one_eq_δ_two (hrow 1) _ e₀
      refine (congrArg SSet.π₀.mk (nat (SimplexCategory.δ 1) ε S)).symm.trans (e₁.trans
        ((congrArg SSet.π₀.mk (nat (SimplexCategory.δ 2) ε S)).trans
          ((cls ((W.obj (op ⦋1⦌)).map ε.op) s₁).trans ?_)))
      rw [retr _ _ hε]
      exact h₂
  obtain ⟨τ, hτ, eτ⟩ := key (SimplexCategory.σ 1) (SimplexCategory.σ 0) (SimplexCategory.δ 2)
    (SimplexCategory.δ 1) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨τ', hτ', eτ'⟩ := key (SimplexCategory.σ 0) (SimplexCategory.σ 1) (SimplexCategory.δ 0)
    (SimplexCategory.δ 0) (by decide) (by decide) (by decide) (by decide)
  exact (isInvertible_congr_of_π₀_mk_eq (hcol 1).1 eτ).1
    (isInvertible_of_triangles (hcol 1) τ τ' hτ hτ' (eτ.trans eτ'.symm))

/-- The simplicial space at the simplex `⦋1⦌` of the second direction is complete. -/
theorem isCompleteSegalSpace_row_one (hrow : ∀ b, IsSegalSpace (row W b))
    (hcol : ∀ a : ℕ, IsCompleteSegalSpace (W.obj (op ⦋a⦌))) (h0 : IsCompleteSegalSpace (row W 0))
    (hg : ∀ {b c : SimplexCategory} (f : b ⟶ c), IsWeakEquivalence ((W.obj (op ⦋0⦌)).map f.op)) :
    IsCompleteSegalSpace (row W 1) := by
  obtain ⟨φ₀, hφ₀, w₀⟩ := h0.exists_comp_ι
  obtain ⟨φ₁, hφ₁, w₁⟩ := (hcol 1).exists_comp_ι
  let s : row W 0 ⟶ row W 1 :=
    Functor.whiskerLeft W ((evaluation _ SSet.{u}).map (SimplexCategory.σ 0).op)
  -- the invertible arrows of the two directions
  let p : (invSpace (row W 1) : SSet.{u}) ⟶ (invSpace (W.obj (op ⦋1⦌)) : SSet.{u}) :=
    SSet.Subcomplex.lift (invSpace (row W 1)).ι (range_le_invSpace (X := W.obj (op ⦋1⦌)) _
      fun t => isInvertible_obj_of_row hrow (fun a => (hcol a).1) h0 hg
        (isInvertible_of_mem_invSpace t.2))
  have hp : p ≫ (invSpace (W.obj (op ⦋1⦌))).ι = (invSpace (row W 1)).ι :=
    SSet.Subcomplex.lift_ι _ _
  let ψ : (invSpace (row W 0) : SSet.{u}) ⟶ (invSpace (row W 1) : SSet.{u}) :=
    SSet.Subcomplex.lift ((invSpace (row W 0)).ι ≫ s.app (op ⦋1⦌)) (range_le_invSpace _
      fun t => (isInvertible_of_mem_invSpace t.2).map s)
  have hψ : ψ ≫ (invSpace (row W 1)).ι = (invSpace (row W 0)).ι ≫ s.app (op ⦋1⦌) :=
    SSet.Subcomplex.lift_ι _ _
  have cond : ∀ {K : SSet.{u}} (a : K ⟶ (invSpace (row W 1) : SSet.{u})) (b : K ⟶ (row W 0) _⦋1⦌),
      a ≫ p = b ≫ φ₁ → a ≫ (invSpace (row W 1)).ι = b ≫ s.app (op ⦋1⦌) := fun a b h => by
    rw [← hp, reassoc_of% h, hφ₁]
    rfl
  have sq : IsPullback ψ (invSpace (row W 0)).ι p φ₁ := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => SSet.Subcomplex.lift c.snd
      (range_le_invSpace (X := row W 0) _ fun t => ?_)) (fun c => ?_)
      (fun c => SSet.Subcomplex.lift_ι _ _) (fun c m h₁ h₂ => ?_)⟩⟩
    · rw [← cancel_mono (invSpace (W.obj (op ⦋1⦌))).ι, Category.assoc, hp, hψ, Category.assoc, hφ₁]
      rfl
    · have e := congrArg (fun η : c.pt ⟶ (row W 1) _⦋1⦌ => η.app (op ⦋0⦌) t)
        (cond c.fst c.snd c.condition)
      have hi := (isInvertible_of_mem_invSpace (c.fst.app (op ⦋0⦌) t).2).map
        (Functor.whiskerLeft W ((evaluation _ SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op))
      have hr : s.app (op ⦋1⦌) ≫ (W.obj (op ⦋1⦌)).map (SimplexCategory.δ (0 : Fin 2)).op = 𝟙 _ :=
        ((W.obj (op ⦋1⦌)).map_comp _ _).symm.trans ((congrArg (fun f => (W.obj (op ⦋1⦌)).map f.op)
          (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1)))).trans ((W.obj (op ⦋1⦌)).map_id _))
      exact (congrArg (IsInvertible (row W 0)) ((congrArg (((W.obj (op ⦋1⦌)).map
        (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)) e).trans (congrArg
          (fun η : (row W 0) _⦋1⦌ ⟶ (row W 0) _⦋1⦌ => η.app (op ⦋0⦌) (c.snd.app (op ⦋0⦌) t))
            hr))).mp hi
    · rw [← cancel_mono (invSpace (row W 1)).ι, Category.assoc, hψ, ← Category.assoc,
        SSet.Subcomplex.lift_ι]
      exact (cond c.fst c.snd c.condition).symm
    · rw [← cancel_mono (invSpace (row W 0)).ι, SSet.Subcomplex.lift_ι]
      exact h₂
  have hfib : Fibration p := by
    have := fibration_invSpace_ι_of_kanComplex (hrow 1).1
    refine fibration_of_isPullback (p := (invSpace (row W 1)).ι) (k := 𝟙 _)
      (f := (invSpace (W.obj (op ⦋1⦌))).ι) ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => c.fst)
        (fun c => Category.comp_id _) (fun c => ?_) (fun c m h₁ h₂ => ?_)⟩⟩
    · rw [Category.id_comp, hp]
    · rw [← cancel_mono (invSpace (W.obj (op ⦋1⦌))).ι, Category.assoc, hp]
      exact c.condition
    · exact (Category.comp_id m).symm.trans h₁
  have := kanComplex_invSpace (hcol 1).1.1
  have := (hcol 1).1.1 0
  obtain ⟨g, hg₁, hg₂⟩ := w₁.exists_homotopyInverse
  have hψw := isWeakEquivalence_of_isPullback_of_homotopyInverse g hg₁ hg₂ sq
  refine ⟨hrow 1, IsWeakEquivalence.of_comp_left (hg (SimplexCategory.σ 0)) ?_⟩
  have e : s.app (op ⦋0⦌) ≫ toInvSpace (row W 1) = φ₀ ≫ ψ := by
    rw [← cancel_mono (invSpace (row W 1)).ι, Category.assoc, toInvSpace_ι, Category.assoc, hψ,
      reassoc_of% hφ₀]
    exact (s.naturality (SimplexCategory.σ 0).op).symm
  exact e ▸ w₀.comp hψw

/-- **Completeness in the first direction at every simplex of the second.** -/
theorem isCompleteSegalSpace_row (hrow : ∀ b, IsSegalSpace (row W b))
    (hcol : ∀ a : ℕ, IsCompleteSegalSpace (W.obj (op ⦋a⦌))) (h0 : IsCompleteSegalSpace (row W 0))
    (hg : ∀ {b c : SimplexCategory} (f : b ⟶ c), IsWeakEquivalence ((W.obj (op ⦋0⦌)).map f.op))
    (b : ℕ) : IsCompleteSegalSpace (row W b) := by
  induction b with
  | zero => exact h0
  | succ b ih =>
    have h₁ := isCompleteSegalSpace_row_one hrow hcol h0 hg
    have hsq := fun a => (hcol a).1.2 b 1
    let ev : ∀ {c c' : SimplexCategory}, (c ⟶ c') →
        (W ⋙ (evaluation _ SSet.{u}).obj (op c') ⟶ W ⋙ (evaluation _ SSet.{u}).obj (op c)) :=
      fun f => Functor.whiskerLeft W ((evaluation _ SSet.{u}).map f.op)
    have w : ev (SimplexCategory.subinterval (n := b + 1) 0 b (by omega)) ≫
        ev (SimplexCategory.const ⦋0⦌ ⦋b⦌ (Fin.last b)) =
          ev (SimplexCategory.subinterval (n := b + 1) b 1 le_rfl) ≫
            ev (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      NatTrans.ext (funext fun a => (hsq a.unop.len).w)
    have hc := isCompleteSegalSpace_hoPullbackFunctor
      (ev (SimplexCategory.const ⦋0⦌ ⦋b⦌ (Fin.last b))) (ev (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      ih h0 h₁
    refine (isCompleteSegalSpace_iff_of_isWeakEquivalence (hoPullbackFunctor.lift w) (fun a => ?_)
      (hrow (b + 1)).1 hc.1.1).2 hc
    have := (hcol a).1.1 0
    have := (hcol a).1.1 1
    have := (hcol a).1.1 b
    exact (hsq a).isWeakEquivalence_lift

end Plane

section NFold

variable {n : ℕ}

/-- The functor inserting two simplices at the places `i` and `j` of the multi-index `k`. -/
def planeFunctor (i j : Fin n) (k : Fin n → SimplexCategory) :
    SimplexCategory × SimplexCategory ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun l => if l = i then CategoryTheory.Prod.fst _ _
    else if l = j then CategoryTheory.Prod.snd _ _ else (Functor.const _).obj (k l)

/-- The two directions `i` and `j` of an n-uple simplicial space, all other indices fixed. -/
def plane (X : NUpleSimplicialSpace.{u} n) (i j : Fin n) (k : Fin n → SimplexCategory) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ (planeFunctor i j k).op ⋙ X)

/-- The rows of the plane are the slices in the direction `i`. -/
theorem row_plane (X : NUpleSimplicialSpace.{u} n) (i j : Fin n) (k : Fin n → SimplexCategory)
    (b : ℕ) :
    row (plane X i j k) b = X.slice i (Function.update k j ⦋b⦌) := by
  have e : Prod.sectL SimplexCategory ⦋b⦌ ⋙ planeFunctor i j k =
      sliceFunctor i (Function.update k j ⦋b⦌) := by
    refine Functor.pi_ext _ _ fun l => ?_
    change Prod.sectL _ _ ⋙ planeFunctor i j k ⋙ Pi.eval _ l = _
    rw [planeFunctor, Functor.pi'_eval, sliceFunctor, Functor.pi'_eval]
    rcases eq_or_ne l i with rfl | hi
    · rw [if_pos rfl, if_pos rfl]
      rfl
    · rw [if_neg hi, if_neg hi]
      rcases eq_or_ne l j with rfl | hj
      · rw [if_pos rfl, Function.update_self]
        rfl
      · rw [if_neg hj, Function.update_of_ne hj]
        rfl
  rw [NUpleSimplicialSpace.slice, ← e]
  rfl

/-- The columns of the plane are the slices in the direction `j`. -/
theorem plane_obj (X : NUpleSimplicialSpace.{u} n) {i j : Fin n} (hij : i ≠ j)
    (k : Fin n → SimplexCategory) (a : ℕ) :
    (plane X i j k).obj (op ⦋a⦌) = X.slice j (Function.update k i ⦋a⦌) := by
  have e : Prod.sectR ⦋a⦌ SimplexCategory ⋙ planeFunctor i j k =
      sliceFunctor j (Function.update k i ⦋a⦌) := by
    refine Functor.pi_ext _ _ fun l => ?_
    change Prod.sectR _ _ ⋙ planeFunctor i j k ⋙ Pi.eval _ l = _
    rw [planeFunctor, Functor.pi'_eval, sliceFunctor, Functor.pi'_eval]
    rcases eq_or_ne l i with rfl | hi
    · rw [if_pos rfl, if_neg hij, Function.update_self]
      rfl
    · rw [if_neg hi, Function.update_of_ne hi]
      rcases eq_or_ne l j with rfl | hj
      · rw [if_pos rfl, if_pos rfl]
        rfl
      · rw [if_neg hj, if_neg hj]
        rfl
  rw [NUpleSimplicialSpace.slice, ← e]
  rfl

/-- With the simplex `⦋0⦌` at the place `i` the plane is constant up to weak equivalence. -/
theorem isWeakEquivalence_plane_zero_map {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X)
    {i j : Fin n} (hij : i < j) (k : Fin n → SimplexCategory) {b c : SimplexCategory} (f : b ⟶ c) :
    IsWeakEquivalence (((plane X i j k).obj (op ⦋0⦌)).map f.op) := by
  have e : (Prod.sectR ⦋0⦌ SimplexCategory ⋙ planeFunctor i j k) ⋙ freezeFunctor i k =
      Prod.sectR ⦋0⦌ SimplexCategory ⋙ planeFunctor i j k := by
    refine Functor.pi_ext _ _ fun l => ?_
    change (Prod.sectR _ _ ⋙ planeFunctor i j k) ⋙ freezeFunctor i k ⋙ Pi.eval _ l =
      Prod.sectR _ _ ⋙ planeFunctor i j k ⋙ Pi.eval _ l
    rw [freezeFunctor, Functor.pi'_eval]
    rcases lt_trichotomy l i with h | rfl | h
    · rw [if_pos h, planeFunctor, Functor.pi'_eval, if_neg h.ne, if_neg (h.trans hij).ne]
      rfl
    · rw [if_neg (lt_irrefl _), if_pos rfl, planeFunctor, Functor.pi'_eval, if_pos rfl]
      rfl
    · rw [if_neg h.not_gt, if_neg h.ne']
      rfl
  have h := isWeakEquivalence_map_of_isEssentiallyConstant (hX.2 i k)
    ((Prod.sectR ⦋0⦌ SimplexCategory ⋙ planeFunctor i j k).map f)
  change IsWeakEquivalence ((((Prod.sectR ⦋0⦌ SimplexCategory ⋙ planeFunctor i j k) ⋙
    freezeFunctor i k).op ⋙ X).map f.op) at h
  rw [e] at h
  exact h

/-- **A complete n-fold Segal space is complete in every direction at every index.** -/
theorem isCompleteSegalSpace_slice {X : NUpleSimplicialSpace.{u} n} (hX : IsCompleteNFoldSegal X)
    (i : Fin n) (k : Fin n → SimplexCategory) : IsCompleteSegalSpace (X.slice i k) := by
  have key : ∀ m : ℕ, (i : ℕ) ≤ m → ∀ k : Fin n → SimplexCategory,
      (∀ l : Fin n, m < l → k l = ⦋0⦌) → IsCompleteSegalSpace (X.slice i k) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro k hk
      have e : zeroAfter i k = k := funext fun l => by
        by_cases h : i < l
        · exact (if_pos h).trans (hk l h).symm
        · exact if_neg h
      exact e ▸ hX.2.2 i k
    | succ m hm ih =>
      intro k hk
      by_cases hn : m + 1 < n
      · let j : Fin n := ⟨m + 1, hn⟩
        have hij : i < j := Fin.lt_def.2 (Nat.lt_succ_of_le hm)
        have h := isCompleteSegalSpace_row (W := plane X i j k)
          (fun b => row_plane X i j k b ▸ hX.1.1 i _) (fun a => ?_) ?_
          (isWeakEquivalence_plane_zero_map hX.1 hij k) (k j).len
        · rwa [row_plane, SimplexCategory.mk_len, Function.update_eq_self] at h
        · rw [plane_obj X hij.ne]
          have e : zeroAfter j (Function.update k i ⦋a⦌) = Function.update k i ⦋a⦌ :=
            funext fun l => by
              by_cases h : j < l
              · exact (if_pos h).trans
                  ((Function.update_of_ne (hij.trans h).ne' _ _).trans (hk l h)).symm
              · exact if_neg h
          exact e ▸ hX.2.2 j _
        · rw [row_plane]
          refine ih _ fun l hl => ?_
          rcases eq_or_ne l j with rfl | hj
          · exact Function.update_self _ _ _
          · rw [Function.update_of_ne hj]
            exact hk l (lt_of_le_of_ne hl fun h => hj (Fin.ext h.symm))
      · exact ih k fun l hl => absurd l.2 (by omega)
  exact key n i.2.le k fun l hl => absurd l.2 (by omega)

end NFold

end Checks.FunctorSpace

end
