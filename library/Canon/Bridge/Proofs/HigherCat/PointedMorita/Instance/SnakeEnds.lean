import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.UnitComposite

/-!
# Moving the middle of a snake to the corners

Let the two short edges of a snake be joined by paths to products of a point with an edge and of
an edge with the point, so that the two paths at the middle vertex followed by two paths of the
corners agree.  Then after moving the ends of the two edges along these paths the snake has paths
with exact middle, and the corners of the moved edges are the inverses of the two paths.

## Main results

* `HigherCat.PointedMorita.PathClass.exists_snake_ends`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.PathClass

open SquareData

variable {C : SquareCalculus.{u}} (P : PathClass C)

/-- **Paths of a snake with exact middle from two routes agreeing after the corners.** -/
theorem exists_snake_ends {B σB : C.Ob 0} {K : C.Ob 2} {Ee Ec : C.Ob 1} {M₁ M₂ : C.Mor 1}
    (hM₁ : P.IsPath M₁) (hM₂ : P.IsPath M₂)
    (M₁s : C.src M₁ = C.res (vtx ![0, 1]) K) (M₁t : C.tgt M₁ = C.ten (C.deg 1 B) Ec)
    (M₂s : C.src M₂ = C.res (vtx ![1, 2]) K) (M₂t : C.tgt M₂ = C.ten Ee (C.deg 1 B))
    {p q : C.Mor 0} (hp : P.IsPath p) (hq : P.IsPath q)
    (ps : C.src p = C.res (vtx ![0]) Ee) (pt : C.tgt p = C.ten B σB)
    (qs : C.src q = C.res (vtx ![1]) Ec) (qt : C.tgt q = C.ten σB B)
    (hm : ∀ h h', C.comp (C.resM (vtx ![1]) M₁) (C.tenM (C.one B) q) h =
      C.comp (C.resM (vtx ![0]) M₂) (C.tenM p (C.one B)) h') :
    ∃ eX cX k₁ k₂ : C.Mor 1, P.IsPath eX ∧ P.IsPath cX ∧ P.IsPath k₁ ∧ P.IsPath k₂ ∧
      C.tgt eX = Ee ∧ C.tgt cX = Ec ∧
      C.res (vtx ![0]) (C.src eX) = C.ten B σB ∧ C.res (vtx ![1]) (C.src cX) = C.ten σB B ∧
      (∀ h, C.comp (C.resM (vtx ![0]) eX) p h = C.one (C.ten B σB)) ∧
      (∀ h, C.comp (C.resM (vtx ![1]) cX) q h = C.one (C.ten σB B)) ∧
      C.src k₁ = C.res (vtx ![0, 1]) K ∧ C.tgt k₁ = C.ten (C.deg 1 B) (C.src cX) ∧
      C.src k₂ = C.res (vtx ![1, 2]) K ∧ C.tgt k₂ = C.ten (C.src eX) (C.deg 1 B) ∧
      C.resM (vtx ![1]) k₁ = C.resM (vtx ![0]) k₂ := by
  obtain ⟨re, hre, res, re₀, -⟩ := P.exists_reframe Ee p (C.one (C.res (vtx ![1]) Ee)) hp
    (P.isPath_one _) ps (C.src_one _)
  obtain ⟨rc, hrc, rcs, -, rc₁⟩ := P.exists_reframe Ec (C.one (C.res (vtx ![0]) Ec)) q
    (P.isPath_one _) hq (C.src_one _) qs
  obtain ⟨eX, eh, eh', heX, -, ee⟩ := P.exists_symm hre
  obtain ⟨cX, ch, ch', hcX, -, ec⟩ := P.exists_symm hrc
  have h₁ : C.tgt M₁ = C.src (C.tenM (C.one (C.deg 1 B)) rc) := by
    rw [C.src_tenM, C.src_one, M₁t, rcs]
  have h₂ : C.tgt M₂ = C.src (C.tenM re (C.one (C.deg 1 B))) := by
    rw [C.src_tenM, C.src_one, M₂t, res]
  refine ⟨eX, cX, C.comp M₁ _ h₁, C.comp M₂ _ h₂, heX, hcX,
    P.isPath_comp h₁ hM₁ (P.isPath_tenM (P.isPath_one _) hrc),
    P.isPath_comp h₂ hM₂ (P.isPath_tenM hre (P.isPath_one _)),
    eh'.trans res, ch'.trans rcs, ?_, ?_, fun h => ?_, fun h => ?_,
    (C.src_comp _ _ _).trans M₁s, ?_, (C.src_comp _ _ _).trans M₂s, ?_, ?_⟩
  · rw [← eh, ← C.tgt_resM, re₀, pt]
  · rw [← ch, ← C.tgt_resM, rc₁, qt]
  · obtain ⟨g, eg⟩ := resM_comp_eq (vtx ![0]) eh' rfl re₀
    rw [← eg, ee, C.resM_one, ← C.tgt_resM, re₀, pt]
  · obtain ⟨g, eg⟩ := resM_comp_eq (vtx ![1]) ch' rfl rc₁
    rw [← eg, ec, C.resM_one, ← C.tgt_resM, rc₁, qt]
  · rw [C.tgt_comp, C.tgt_tenM, C.tgt_one, ch]
  · rw [C.tgt_comp, C.tgt_tenM, C.tgt_one, eh]
  · obtain ⟨g₁, eg₁⟩ := resM_comp_eq (vtx ![1]) h₁ rfl
      (by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, rc₁] :
        C.resM (vtx ![1]) (C.tenM (C.one (C.deg 1 B)) rc) = C.tenM (C.one B) q)
    obtain ⟨g₂, eg₂⟩ := resM_comp_eq (vtx ![0]) h₂ rfl
      (by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, re₀] :
        C.resM (vtx ![0]) (C.tenM re (C.one (C.deg 1 B))) = C.tenM p (C.one B))
    exact eg₁.trans ((hm g₁ g₂).trans eg₂.symm)

end HigherCat.PointedMorita.PathClass
