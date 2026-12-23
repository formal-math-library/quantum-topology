import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingData
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectSources

/-!
# Sources of the data of an object from two halves

Binding data of an evaluation from `B ⊗ σB` to the unit and of a coevaluation from the unit to
`σB ⊗ B`, with invertible snakes and a horizontal snake whose edges lead to the two edges, are
sources of the data of the object.

## Main definitions

* `HigherCat.PointedMorita.BindingData.HorizontalSnake`
* `HigherCat.PointedMorita.BindingData.objectSources`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.BindingData

open SquareData

/-- A horizontal snake whose edges lead by arrows to the edges `Ef` and `Eg`, with corners
differing from `p` and `q` by products of arrows. -/
structure HorizontalSnake (C₀ : SquareData.{u}) (B σB : C₀.Ob 0) (Ef Eg : C₀.Ob 1)
    (p q : C₀.Mor 0) : Type u where
  /-- The snake. -/
  K : C₀.Ob 2
  /-- The edge over the evaluation. -/
  eX : C₀.Mor 1
  /-- The edge over the coevaluation. -/
  cX : C₀.Mor 1
  /-- The first edge of the snake. -/
  k₁ : C₀.Mor 1
  /-- The second edge of the snake. -/
  k₂ : C₀.Mor 1
  /-- The long edge of the snake. -/
  k₃ : C₀.Mor 1
  tgt_eX : C₀.tgt eX = Ef
  tgt_cX : C₀.tgt cX = Eg
  src_eX₀ : C₀.res (vtx ![0]) (C₀.src eX) = C₀.ten B σB
  src_cX₁ : C₀.res (vtx ![1]) (C₀.src cX) = C₀.ten σB B
  eX₀ : ∃ a b : C₀.Mor 0, C₀.src a = B ∧ C₀.tgt a = B ∧ C₀.src b = σB ∧ C₀.tgt b = σB ∧
    ∀ h, C₀.comp (C₀.resM (vtx ![0]) eX) p h = C₀.tenM a b
  cX₁ : ∃ a b : C₀.Mor 0, C₀.src a = σB ∧ C₀.tgt a = σB ∧ C₀.src b = B ∧ C₀.tgt b = B ∧
    ∀ h, C₀.comp (C₀.resM (vtx ![1]) cX) q h = C₀.tenM a b
  src_k₁ : C₀.src k₁ = C₀.res (vtx ![0, 1]) K
  tgt_k₁ : C₀.tgt k₁ = C₀.ten (C₀.deg 1 B) (C₀.src cX)
  src_k₂ : C₀.src k₂ = C₀.res (vtx ![1, 2]) K
  tgt_k₂ : C₀.tgt k₂ = C₀.ten (C₀.src eX) (C₀.deg 1 B)
  middle : C₀.resM (vtx ![1]) k₁ = C₀.resM (vtx ![0]) k₂
  src_k₃ : C₀.src k₃ = C₀.res (vtx ![0, 2]) K
  tgt_k₃ : C₀.tgt k₃ = C₀.deg 1 B

variable {C₀ C : SquareCalculus.{u}} {U : C₀.toSquareData.Hom C.toSquareData} {P₀ : PathClass C₀}
  {B σB : C₀.Ob 0}

variable {e c : C.Mor 0}

/-- **Sources of the data of an object from two halves.** -/
def objectSources (L : BindingData U e (C₀.ten B σB) (C₀.unit 0))
    (M : BindingData U c (C₀.unit 0) (C₀.ten σB B)) (hP₀ : ∀ {n : ℕ} (f : C₀.Mor n), P₀.IsPath f)
    (es : C.src e = C.ten (U.ob B) (U.ob σB)) (et : C.tgt e = C.unit 0)
    (cs : C.src c = C.unit 0) (ct : C.tgt c = C.ten (U.ob σB) (U.ob B))
    (hs : ∀ h, C.IsIso (C.comp (C.tenM (C.one (U.ob B)) c) (C.tenM e (C.one (U.ob B))) h))
    (hs' : ∀ h, C.IsIso (C.comp (C.tenM c (C.one (U.ob σB))) (C.tenM (C.one (U.ob σB)) e) h))
    (H : HorizontalSnake C₀.toSquareData B σB L.E M.E L.p M.o) : ObjectSources U P₀ B where
  σB := σB
  e := e
  c := c
  src_e := es
  tgt_e := et
  src_c := cs
  tgt_c := ct
  snake := hs
  snake' := hs'
  Ef := L.E
  Eg := M.E
  p := L.p
  o := L.o
  o' := M.p
  q := M.o
  isPath_p := hP₀ _
  isPath_o := hP₀ _
  isPath_o' := hP₀ _
  isPath_q := hP₀ _
  src_p := L.src_p
  src_o := L.src_o
  src_o' := M.src_p
  src_q := M.src_o
  tgt_p := L.tgt_p
  tgt_o := L.tgt_o
  tgt_o' := M.tgt_p
  tgt_q := M.tgt_o
  f := L.f
  f' := L.f'
  g := M.f
  g' := M.f'
  src_f := L.src_f
  tgt_f := L.tgt_f
  f₁ := L.f₁
  src_f' := L.src_f'
  tgt_f' := L.tgt_f'
  f'₀ := L.f'₀
  f'₁ := L.f'₁
  paste_f := L.paste
  link_e := L.link
  src_g := M.src_f
  tgt_g := M.tgt_f
  g₁ := M.f₁
  src_g' := M.src_f'
  tgt_g' := M.tgt_f'
  g'₀ := M.f'₀
  g'₁ := M.f'₁
  paste_g := M.paste
  link_c := M.link
  K := H.K
  eX := H.eX
  cX := H.cX
  k₁ := H.k₁
  k₂ := H.k₂
  k₃ := H.k₃
  isPath_eX := hP₀ _
  isPath_cX := hP₀ _
  isPath_k₁ := hP₀ _
  isPath_k₂ := hP₀ _
  isPath_k₃ := hP₀ _
  tgt_eX := H.tgt_eX
  tgt_cX := H.tgt_cX
  src_eX₀ := H.src_eX₀
  src_cX₁ := H.src_cX₁
  eX₀ := H.eX₀.imp fun _ => Exists.imp fun _ h => ⟨hP₀ _, hP₀ _, h⟩
  cX₁ := H.cX₁.imp fun _ => Exists.imp fun _ h => ⟨hP₀ _, hP₀ _, h⟩
  src_k₁ := H.src_k₁
  tgt_k₁ := H.tgt_k₁
  src_k₂ := H.src_k₂
  tgt_k₂ := H.tgt_k₂
  middle := H.middle
  src_k₃ := H.src_k₃
  tgt_k₃ := H.tgt_k₃

end HigherCat.PointedMorita.BindingData
