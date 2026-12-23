/-
The underlying manifolds of decorated bordisms.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ManifoldCharts
import Canon.Lemmas.FurtherTheory.PointDefects.Raise

/-!
# Underlying bordisms

The underlying manifolds of decorated objects and bordisms are decorated objects and bordisms for
the data of plain manifolds.

## Main definitions

* `DefectTQFT.DefectObj.plain`, `DefectTQFT.DefectBordism.plain`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

variable {n : ℕ}

namespace StratifiedComplex

variable {c : ℕ} {L : Fin (n + 1) → Type u}

/-- The cone on a link in the underlying manifold. -/
theorem endCone_underlying (M : StratifiedComplex L (c + 1)) (v : ℕ) (κ : ℤˣ) :
    M.underlying.endCone v κ = (M.endCone v κ).underlying := by
  have hl : ∀ u, (M.underlying.endCone v κ).label u = (M.endCone v κ).underlying.label u :=
    fun u => by
      simp only [endCone, StratifiedComplex.underlying]
      split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => ?_
  have hu' : (M.endCone v κ).underlying.IsTop u := by simpa only [IsTop, hl] using hu
  have hu'' := (orient_underlying hu').1
  obtain ⟨y, hy, hyc⟩ := id hu
  obtain ⟨-, -, hy', hc⟩ := label_endCone_eq hy
  have hT : M.underlying.IsTop (insert v ((u.erase 0).image (· - 1))) :=
    ⟨y, hy', le_antisymm (M.underlying.card_le hy') (by
      have := pred_card_le_card_erase (a := 0) (s := u)
      omega)⟩
  rw [(orient_underlying hu').2]
  refine (if_pos hu).trans (Eq.trans ?_ (if_pos hu'').symm)
  rw [(orient_underlying hT).2]

/-- The vertices of the underlying manifold. -/
theorem vertices_underlying (P : StratifiedComplex L c) : P.underlying.vertices = P.vertices := by
  rw [vertices, faces_underlying, vertices]

/-- Isomorphisms relative to marked simplices are ones of the underlying manifolds. -/
theorem EquivalentRel.underlying {B : Set (Finset ℕ)} {P Q : StratifiedComplex L c} {f g : ℕ → ℕ}
    (h : EquivalentRel B (P, f) (Q, g)) : EquivalentRel B (P.underlying, f) (Q.underlying, g) := by
  obtain ⟨e, he⟩ := h
  refine ⟨_, FurtherTheory.PointDefects.fixes_isoOfFaces he (faces_underlying P)
    (faces_underlying Q) (fun s hs t ht _ => ?_) (fun _ => orient_underlying)
    fun _ => orient_underlying⟩
  obtain ⟨x, hx : P.label s = _⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨y, hy : Q.label t = _⟩ := Option.isSome_iff_exists.1 ht
  simp [StratifiedComplex.underlying, hx, hy]

end StratifiedComplex

open StratifiedComplex

variable {D : DefectData.{u} n} {M N : DefectObj D}

/-- The underlying closed manifold of a decorated one. -/
def DefectObj.plain (M : DefectObj D) (hn : 1 < n) : DefectObj (DefectData.closed.{u} n) where
  complex := M.complex.underlying
  isModelled v hv := (M.isModelled v ((faces_underlying _).le hv)).underlying hn

/-- The underlying bordism of a decorated one. -/
def DefectBordism.plain (W : DefectBordism M N) (hn : 1 < n) :
    DefectBordism (M.plain hn) (N.plain hn) where
  complex := W.complex.underlying
  inMap := W.inMap
  outMap := W.outMap
  injOn_in := vertices_underlying M.complex ▸ W.injOn_in
  injOn_out := vertices_underlying N.complex ▸ W.injOn_out
  label_in s hs := congrArg (Option.map _) (W.label_in s ((faces_underlying M.complex).le hs))
  label_out s hs := congrArg (Option.map _) (W.label_out s ((faces_underlying N.complex).le hs))
  disjoint_ends := (vertices_underlying M.complex).symm ▸ (vertices_underlying N.complex).symm ▸
    W.disjoint_ends
  isModelled v hv hi ho := (W.isModelled v ((faces_underlying W.complex).le hv)
    (vertices_underlying M.complex ▸ hi) (vertices_underlying N.complex ▸ ho)).underlying (by omega)
  cone_in v hv := by
    have h := (W.cone_in v ((faces_underlying M.complex).le hv)).underlying
    rwa [← link_underlying, ← endCone_underlying, ← faces_underlying (M.complex.link v),
      ← link_underlying] at h
  cone_out v hv := by
    have h := (W.cone_out v ((faces_underlying N.complex).le hv)).underlying
    rwa [← link_underlying, ← endCone_underlying, ← faces_underlying (N.complex.link v),
      ← link_underlying] at h

end DefectTQFT
