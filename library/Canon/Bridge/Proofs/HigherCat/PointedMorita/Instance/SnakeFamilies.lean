import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictGluing
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingHalves
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeEnds

/-!
# Horizontal snakes of families from routes of chains

In a weak calculus in which every arrow is a path let the two short edges of a chain of length
two be joined to products of a point with an edge and of an edge with the point, and the long one
to the degenerate edge of the point, so that the two routes at the middle agree after two corner
arrows. Then the families have a horizontal snake, with corners any arrows differing from the two
by products of loops.

## Main result

* `HigherCat.PointedMorita.WeakCalculus.exists_horizontalSnake`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.WeakCalculus

open SquareData

variable {E : WeakCalculus.{u}}

/-- **A horizontal snake of families from two routes of chains which agree at the middle.** -/
theorem exists_horizontalSnake (hpaths : ∀ {n : ℕ} (f : E.Mor n), E.IsPath f) {B σB : E.Ob 0}
    {K : E.Ob 2} {Ee Ec : E.Ob 1} {M₁ M₂ M₃ : E.Mor 1}
    (M₁s : E.src M₁ = E.res (vtx ![0, 1]) K) (M₁t : E.tgt M₁ = E.ten (E.deg 1 B) Ec)
    (M₂s : E.src M₂ = E.res (vtx ![1, 2]) K) (M₂t : E.tgt M₂ = E.ten Ee (E.deg 1 B))
    (M₃s : E.src M₃ = E.res (vtx ![0, 2]) K) (M₃t : E.tgt M₃ = E.deg 1 B)
    {p₀ q₀ p q : E.Mor 0}
    (ps : E.src p₀ = E.res (vtx ![0]) Ee) (pt : E.tgt p₀ = E.ten B σB)
    (qs : E.src q₀ = E.res (vtx ![1]) Ec) (qt : E.tgt q₀ = E.ten σB B)
    (hm : ∀ h h', E.comp (E.resM (vtx ![1]) M₁) (E.tenM (E.one B) q₀) h =
      E.comp (E.resM (vtx ![0]) M₂) (E.tenM p₀ (E.one B)) h')
    (hp : ∃ (a b : E.Mor 0) (g : E.tgt p₀ = E.src (E.tenM a b)), E.src a = B ∧ E.tgt a = B ∧
      E.src b = σB ∧ E.tgt b = σB ∧ p = E.comp p₀ (E.tenM a b) g)
    (hq : ∃ (a b : E.Mor 0) (g : E.tgt q₀ = E.src (E.tenM a b)), E.src a = σB ∧ E.tgt a = σB ∧
      E.src b = B ∧ E.tgt b = B ∧ q = E.comp q₀ (E.tenM a b) g) :
    Nonempty (BindingData.HorizontalSnake E.families (Family.of B) (Family.of σB)
      (Family.of Ee) (Family.of Ec) (FamilyHom.of p) (FamilyHom.of q)) := by
  have hP : ∀ {n : ℕ} (f : E.Mor n), E.pathClass.IsPath (FamilyHom.of f) :=
    fun f => FamilyHom.isPath_of (hpaths f)
  have hdeg : Family.of (E.deg 1 B) = E.families.deg 1 (Family.of B) :=
    (Family.restrict_of _ _).symm
  have hone : FamilyHom.of (E.one B) = E.families.one (Family.of B) := FamilyHom.of_one _
  obtain ⟨eX, cX, k₁, k₂, -, -, -, -, et, ct, e₀, c₁, hep, hcq, k₁s, k₁t, k₂s, k₂t, hmid⟩ :=
    E.pathClass.exists_snake_ends (B := Family.of B) (σB := Family.of σB) (K := Family.of K)
      (Ee := Family.of Ee) (Ec := Family.of Ec) (hP M₁) (hP M₂)
      ((congrArg Family.of M₁s).trans (Family.restrict_of _ _).symm)
      ((congrArg Family.of M₁t).trans ((Family.tensor_of _ _).symm.trans
        (congrArg (Family.tensor · _) hdeg)))
      ((congrArg Family.of M₂s).trans (Family.restrict_of _ _).symm)
      ((congrArg Family.of M₂t).trans ((Family.tensor_of _ _).symm.trans
        (congrArg (Family.tensor _ ·) hdeg)))
      (hP p₀) (hP q₀)
      ((congrArg Family.of ps).trans (Family.restrict_of _ _).symm)
      ((congrArg Family.of pt).trans (Family.tensor_of _ _).symm)
      ((congrArg Family.of qs).trans (Family.restrict_of _ _).symm)
      ((congrArg Family.of qt).trans (Family.tensor_of _ _).symm)
      (fun h h' => by
        have g : E.tgt (E.resM (vtx ![1]) M₁) = E.src (E.tenM (E.one B) q₀) := by
          rw [E.tgt_resM, M₁t, E.res_ten, E.res_deg, E.deg_zero, E.src_tenM, E.src_one, qs]
        have g' : E.tgt (E.resM (vtx ![0]) M₂) = E.src (E.tenM p₀ (E.one B)) := by
          rw [E.tgt_resM, M₂t, E.res_ten, E.res_deg, E.deg_zero, E.src_tenM, E.src_one, ps]
        refine (E.families.comp_congr (FamilyHom.restrict_of _ _)
          ((congrArg (fun f => E.families.tenM f (FamilyHom.of q₀)) hone.symm).trans
            (FamilyHom.tensor_of _ _)) h).trans ((FamilyHom.of_comp _ _ g).symm.trans ?_)
        refine (congrArg FamilyHom.of (hm g g')).trans ((FamilyHom.of_comp _ _ g').trans ?_)
        exact (E.families.comp_congr (FamilyHom.restrict_of _ _)
          ((congrArg (E.families.tenM (FamilyHom.of p₀)) hone.symm).trans
            (FamilyHom.tensor_of _ _)) h').symm)
  obtain ⟨a, b, g, as, at', bs, bt, rfl⟩ := hp
  obtain ⟨c, d, g', cs, ct', ds, dt, rfl⟩ := hq
  refine ⟨{
    K := Family.of K
    eX := eX
    cX := cX
    k₁ := k₁
    k₂ := k₂
    k₃ := FamilyHom.of M₃
    tgt_eX := et
    tgt_cX := ct
    src_eX₀ := e₀
    src_cX₁ := c₁
    eX₀ := ⟨FamilyHom.of a, FamilyHom.of b, congrArg Family.of as, congrArg Family.of at',
      congrArg Family.of bs, congrArg Family.of bt, fun h => ?_⟩
    cX₁ := ⟨FamilyHom.of c, FamilyHom.of d, congrArg Family.of cs, congrArg Family.of ct',
      congrArg Family.of ds, congrArg Family.of dt, fun h => ?_⟩
    src_k₁ := k₁s
    tgt_k₁ := k₁t
    src_k₂ := k₂s
    tgt_k₂ := k₂t
    middle := hmid
    src_k₃ := (congrArg Family.of M₃s).trans (Family.restrict_of _ _).symm
    tgt_k₃ := (congrArg Family.of M₃t).trans hdeg }⟩
  · have k : E.families.tgt (E.families.resM (vtx ![0]) eX) =
        E.families.src (FamilyHom.of p₀) :=
      (E.families.tgt_resM _ _).trans ((congrArg _ et).trans
        ((Family.restrict_of _ _).trans (congrArg Family.of ps.symm)))
    have k' : E.families.tgt (FamilyHom.of p₀) = E.families.src (FamilyHom.of (E.tenM a b)) :=
      congrArg Family.of g
    refine (E.families.comp_congr rfl (FamilyHom.of_comp p₀ _ g) h).trans ?_
    refine (E.families.assoc _ _ _ k k').symm.trans ((E.families.comp_congr (hep k) rfl _).trans ?_)
    exact (E.families.one_comp' _).trans (FamilyHom.tensor_of a b).symm
  · have k : E.families.tgt (E.families.resM (vtx ![1]) cX) =
        E.families.src (FamilyHom.of q₀) :=
      (E.families.tgt_resM _ _).trans ((congrArg _ ct).trans
        ((Family.restrict_of _ _).trans (congrArg Family.of qs.symm)))
    have k' : E.families.tgt (FamilyHom.of q₀) = E.families.src (FamilyHom.of (E.tenM c d)) :=
      congrArg Family.of g'
    refine (E.families.comp_congr rfl (FamilyHom.of_comp q₀ _ g') h).trans ?_
    refine (E.families.assoc _ _ _ k k').symm.trans ((E.families.comp_congr (hcq k) rfl _).trans ?_)
    exact (E.families.one_comp' _).trans (FamilyHom.tensor_of c d).symm

end HigherCat.PointedMorita.WeakCalculus
