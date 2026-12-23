import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers

/-!
# The simplicial space of arrows out of a point

A simplicial space shifted by one vertex maps to the constant space on its level `0` by the new
first vertex.  Its homotopy fibre over a point `x` is the simplicial space of arrows out of `x`,
which maps to the original one by forgetting the first vertex.  It is a Segal space if the
original one is, and a square that is a homotopy pullback at every level gives such a square.

## Main definitions and results

* `HigherCat.decalage`, `HigherCat.underSlice`, `HigherCat.underSlice.forget`,
  `HigherCat.underSlice.map`
* `HigherCat.isSegalSpace_underSlice`, `HigherCat.isHomotopyPullback_underSlice_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- Adjoining a first vertex to simplices. -/
def shiftUp : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map {a b} θ := SimplexCategory.Hom.mk
    ⟨(Fin.cases 0 fun i => (θ.toOrderHom i).succ : Fin (a.len + 2) → Fin (b.len + 2)), by
      intro i j h
      induction i using Fin.cases with
      | zero => simp
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd h (by simp)
        | succ j => simpa using θ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩
  map_id a := by
    ext i : 3
    induction i using Fin.cases <;> rfl
  map_comp f g := by
    ext i : 3
    induction i using Fin.cases <;> rfl

/-- The simplicial space shifted by one vertex. -/
abbrev decalage (X : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} := shiftUp.op ⋙ X

variable {X X' : SimplicialObject SSet.{u}}

/-- The new first vertex. -/
def decalage.vertex (X : SimplicialObject SSet.{u}) : decalage X ⟶ constSimplicialSpace (X _⦋0⦌) where
  app a := X.map (SimplexCategory.const ⦋0⦌ (shiftUp.obj a.unop) 0).op
  naturality a b θ := by
    change X.map _ ≫ X.map _ = X.map _ ≫ 𝟙 _
    rw [← X.map_comp, Category.comp_id]
    exact congrArg X.map (Quiver.Hom.unop_inj (by ext i : 3; rfl))

/-- Forgetting the new first vertex. -/
def decalage.forget (X : SimplicialObject SSet.{u}) : decalage X ⟶ X where
  app a := X.map (SimplexCategory.δ (n := a.unop.len) 0).op
  naturality a b θ := by
    exact (X.map_comp _ _).symm.trans
      ((congrArg X.map (Quiver.Hom.unop_inj (by ext i : 3; rfl))).trans (X.map_comp _ _))

/-- A Segal space shifted by one vertex is a Segal space. -/
theorem isSegalSpace_decalage (hX : IsSegalSpace X) : IsSegalSpace (decalage X) := by
  refine ⟨fun n => hX.1 (n + 1), fun m n => ?_⟩
  have : ∀ a : SimplexCategoryᵒᵖ, SSet.KanComplex (X.obj a) := fun a => hX.1 a.unop.len
  have cg : ∀ {W P Q R : SSet.{u}} {p p' : W ⟶ P} {q q' : W ⟶ Q} {r r' : P ⟶ R} {t t' : Q ⟶ R},
      p = p' → q = q' → r = r' → t = t' → IsHomotopyPullback p q r t →
        IsHomotopyPullback p' q' r' t' := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl h
    exact h
  -- the square is cancelled from two squares of the space
  change IsHomotopyPullback (X.map (shiftUp.map _).op) (X.map (shiftUp.map _).op)
    (X.map (shiftUp.map _).op) (X.map (shiftUp.map _).op)
  refine (IsHomotopyPullback.paste_iff
    (yR := X.map (SimplexCategory.δ (n := n) 0).op)
    (h := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
    (k := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) ?_ ?_).1 ?_
  · refine cg (map_op_eq_of_val (a := 1) (b := n + 1) fun i => ?_)
      (map_op_eq_of_val fun i => ?_) rfl rfl
      (hX.isHomotopyPullback_segal (m := 1) (n := n) (N := n + 1) (Nat.add_comm n 1))
    · induction i using Fin.cases with
      | zero => rfl
      | succ i => fin_cases i; rfl
    · exact rfl
  · refine (X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj ?_)).trans
      (X.map_comp _ _))
    ext i : 3
    apply Fin.ext
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      change m + 0 + 1 = 0 + m + 1
      omega
  · refine cg (map_op_eq_of_val (a := m + 1) (b := m + n + 1) fun i => ?_)
      ((map_op_eq_of_val (a := n) (b := m + n + 1) fun i => ?_).trans (X.map_comp _ _))
      ((map_op_eq_of_val (a := 0) (b := m + 1) fun i => ?_).trans (X.map_comp _ _)) rfl
      (hX.isHomotopyPullback_segal (m := m + 1) (n := n) (N := m + n + 1) (by omega))
    · induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        change (i : ℕ) + 1 + 0 = (i : ℕ) + 0 + 1
        omega
    · change (i : ℕ) + (m + 1) = (i : ℕ) + m + 1
      omega
    · fin_cases i
      rfl

/-- The map of shifted spaces. -/
abbrev decalageMap (φ : X ⟶ X') : decalage X ⟶ decalage X' := Functor.whiskerLeft shiftUp.op φ

/-- The first vertices of the map of shifted spaces. -/
theorem decalage.vertex_naturality (φ : X ⟶ X') :
    decalage.vertex X ≫ constSpaceMap (φ.app (op ⦋0⦌)) = decalageMap φ ≫ decalage.vertex X' :=
  NatTrans.ext (funext fun _ => φ.naturality _)

/-- The maps of shifted spaces commute with the first vertices at every level. -/
theorem decalage.vertex_app_naturality (φ : X ⟶ X') (b : SimplexCategoryᵒᵖ) :
    (decalage.vertex X).app b ≫ φ.app (op ⦋0⦌) =
      φ.app (shiftUp.op.obj b) ≫ (decalage.vertex X').app b :=
  congrArg (fun t => t.app b) (decalage.vertex_naturality φ)

/-- A map carries the point to the point. -/
theorem const_comp_app_zero (φ : X ⟶ X') {x : (X _⦋0⦌) _⦋0⦌} {x' : (X' _⦋0⦌) _⦋0⦌}
    (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') :
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌) ≫ φ.app (op ⦋0⦌) = 𝟙 _ ≫ SSet.const x' := by
  rw [SSet.const_comp, hx, Category.id_comp]

variable (X) in
/-- The simplicial space of arrows out of a point: the homotopy fibre of the first vertex. -/
noncomputable abbrev underSlice (x : (X _⦋0⦌) _⦋0⦌) : SimplicialObject SSet.{u} :=
  hoPullbackFunctor (decalage.vertex X)
    (constSpaceMap (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌))

/-- Forgetting the first vertex. -/
noncomputable def underSlice.forget (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌) :
    underSlice X x ⟶ X :=
  hoPullbackFunctor.fst _ _ ≫ decalage.forget X

/-- The map of spaces of arrows out of a point and out of its image. -/
noncomputable def underSlice.map (φ : X ⟶ X') {x : (X _⦋0⦌) _⦋0⦌} {x' : (X' _⦋0⦌) _⦋0⦌}
    (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') : underSlice X x ⟶ underSlice X' x' :=
  hoPullbackFunctor.map (decalageMap φ) (𝟙 _) (constSpaceMap (φ.app (op ⦋0⦌)))
    (decalage.vertex_naturality φ)
    (NatTrans.ext (funext fun _ => const_comp_app_zero φ hx))

/-- The arrows out of a point of a Segal space form a Segal space. -/
theorem isSegalSpace_underSlice (hX : IsSegalSpace X) (x : (X _⦋0⦌) _⦋0⦌) :
    IsSegalSpace (underSlice X x) :=
  haveI := hX.1 0
  haveI : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  isSegalSpace_hoPullbackFunctor _ _ (isSegalSpace_decalage hX) (isSegalSpace_const _)
    (isSegalSpace_const _)

section Square

variable {W A B C : SimplicialObject SSet.{u}} {da : W ⟶ A} {db : W ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

/-- A square that is a homotopy pullback at every level gives one of the arrows out of a point
of the corner and out of its images. -/
theorem isHomotopyPullback_underSlice_map (sW : IsSegalSpace W) (sA : IsSegalSpace A)
    (sB : IsSegalSpace B) (sC : IsSegalSpace C)
    (h : ∀ b, IsHomotopyPullback (da.app b) (db.app b) (f.app b) (g.app b))
    {x : (W _⦋0⦌) _⦋0⦌} {xA : (A _⦋0⦌) _⦋0⦌} {xB : (B _⦋0⦌) _⦋0⦌} {z : (C _⦋0⦌) _⦋0⦌}
    (hA : (da.app (op ⦋0⦌)).app (op ⦋0⦌) x = xA) (hB : (db.app (op ⦋0⦌)).app (op ⦋0⦌) x = xB)
    (hf : (f.app (op ⦋0⦌)).app (op ⦋0⦌) xA = z) (hg : (g.app (op ⦋0⦌)).app (op ⦋0⦌) xB = z)
    (b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback ((underSlice.map da hA).app b) ((underSlice.map db hB).app b)
      ((underSlice.map f hf).app b) ((underSlice.map g hg).app b) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : ∀ c, SSet.KanComplex (W.obj c) := fun c => sW.1 c.unop.len
  have : ∀ c, SSet.KanComplex (A.obj c) := fun c => sA.1 c.unop.len
  have : ∀ c, SSet.KanComplex (B.obj c) := fun c => sB.1 c.unop.len
  have : ∀ c, SSet.KanComplex (C.obj c) := fun c => sC.1 c.unop.len
  have hd := h (shiftUp.op.obj b)
  have h₀ := h (op ⦋0⦌)
  have hp : IsHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) :=
    isHomotopyPullback_id_left _
  have : ∀ {X : SimplicialObject SSet.{u}} [∀ c, SSet.KanComplex (X.obj c)] (c),
      SSet.KanComplex ((decalage X).obj c) :=
    fun {X} h c => h (shiftUp.op.obj c)
  have : ∀ {X : SimplicialObject SSet.{u}} [∀ c, SSet.KanComplex (X.obj c)] (c),
      SSet.KanComplex ((constSimplicialSpace (X _⦋0⦌)).obj c) :=
    fun {X} h _ => h (op ⦋0⦌)
  have : ∀ c, SSet.KanComplex ((constSimplicialSpace (Δ[0] : SSet.{u})).obj c) := fun _ => ‹_›
  have : ∀ c, SSet.KanComplex ((underSlice A xA).obj c) := fun c =>
    (isSegalSpace_underSlice sA xA).1 c.unop.len
  have : ∀ c, SSet.KanComplex ((underSlice B xB).obj c) := fun c =>
    (isSegalSpace_underSlice sB xB).1 c.unop.len
  have : ∀ c, SSet.KanComplex ((underSlice C z).obj c) := fun c =>
    (isSegalSpace_underSlice sC z).1 c.unop.len
  have : ∀ c, SSet.KanComplex ((underSlice W x).obj c) := fun c =>
    (isSegalSpace_underSlice sW x).1 c.unop.len
  have da₁ := decalage.vertex_app_naturality da b
  have db₁ := decalage.vertex_app_naturality db b
  have f₁ := decalage.vertex_app_naturality f b
  have g₁ := decalage.vertex_app_naturality g b
  have da₂ := const_comp_app_zero da hA
  have db₂ := const_comp_app_zero db hB
  have f₂ := const_comp_app_zero f hf
  have g₂ := const_comp_app_zero g hg
  have w : (underSlice.map da hA).app b ≫ (underSlice.map f hf).app b =
      (underSlice.map db hB).app b ≫ (underSlice.map g hg).app b :=
    (hoPullback.map_comp _ _ _ da₁ da₂ _ _ _ f₁ f₂).trans
      ((hoPullback.map_congr _ _ hd.w hp.w h₀.w).trans
        (hoPullback.map_comp _ _ _ db₁ db₂ _ _ _ g₁ g₂).symm)
  exact .of_isWeakEquivalence_lift w (Bridge.isWeakEquivalence_lift_hoPullback_map
    (wX := hd.w) (wY := hp.w) (wZ := h₀.w) da₁ da₂ db₁ db₂ f₁ f₂ g₁ g₂
    hd.isWeakEquivalence_lift hp.isWeakEquivalence_lift h₀.isWeakEquivalence_lift w)

end Square

end HigherCat
