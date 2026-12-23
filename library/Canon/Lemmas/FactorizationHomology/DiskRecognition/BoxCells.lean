/-
Isomorphisms of paths of boxes.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.BoxPaths
import Canon.Lemmas.FactorizationHomology.DiskRecognition.Data

/-!
# Isomorphisms of paths of boxes

A path of boxes between two embeddings of planes gives an isomorphism between their values, which
depends on the labels of the boxes alone.

* `DiskFrame.IsBoxCell l r s c`: the morphism `c` is a component of such an isomorphism.
* `IsBoxCell.eq`: there is at most one; `IsBoxCell.comp` and `IsBoxCell.mul`.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.DiskRecognition.DiskFrame

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k] {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
  {A : CategoryTheory.Pr.{w, w, w+1} k} (F : DiskFrame D A) {n : ℕ}

/-- The frame of several planes. -/
abbrev family (n : ℕ) : Frame D :=
  F.isOperadic.frame ⟨planes n, isDiskFamily_planes n⟩ (B := fun _ => A) fun _ => F.plane

/-- The projection to a plane. -/
def proj (j : Fin n) : F.family n ⟶ F.plane.frame :=
  F.isOperadic.toMember (X := ⟨planes n, isDiskFamily_planes n⟩) (B := fun _ => A)
    (fun _ => F.plane) j

theorem apart_proj {i j : Fin n} (hij : i ≠ j) : Apart (F.proj i) (F.proj j) :=
  F.isOperadic.apart_proj (X := ⟨planes n, isDiskFamily_planes n⟩) (B := fun _ => A)
    (fun _ => F.plane) hij

variable {F}

/-- The morphism is a component of the isomorphism of a path of boxes. -/
def IsBoxCell (l : Fin n → Option Bool) (r s : F.family n ⟶ F.plane.frame) {x : Fin n → A.carrier}
    (c : (Hom.functor r.read).obj x 0 ⟶ (Hom.functor s.read).obj x 0) : Prop :=
  ∃ γ : Path r.hom s.hom, IsBoxPath l γ ∧ cellApp (Frame.cell r s γ) x 0 = c

variable {l l' l'' : Fin n → Option Bool} {r s t r' s' t' : F.family n ⟶ F.plane.frame}
  {x : Fin n → A.carrier}

theorem IsBoxCell.comp {c : (Hom.functor r.read).obj x 0 ⟶ (Hom.functor s.read).obj x 0}
    {d : (Hom.functor s.read).obj x 0 ⟶ (Hom.functor t.read).obj x 0}
    (hc : IsBoxCell l r s c) (hd : IsBoxCell l' s t d) (h : ∀ i, l i = l' i := by decide) :
    IsBoxCell l r t (c ≫ d) := by
  obtain rfl : l = l' := funext h
  obtain ⟨γ, hγ, rfl⟩ := hc
  obtain ⟨δ, hδ, rfl⟩ := hd
  exact ⟨γ.trans δ, hγ.trans hδ, by rw [Frame.cell_trans]; rfl⟩

theorem IsBoxCell.eq {c c' : (Hom.functor r.read).obj x 0 ⟶ (Hom.functor s.read).obj x 0}
    (hc : IsBoxCell l r s c) (hc' : IsBoxCell l' r s c') (h : ∀ i, l i = l' i := by decide) :
    c = c' := by
  obtain rfl : l = l' := funext h
  obtain ⟨γ, hγ, rfl⟩ := hc
  obtain ⟨γ', hγ', rfl⟩ := hc'
  rw [Frame.cell_congr (hγ.homotopic hγ')]

theorem isBoxCell_id (h : IsBoxPath l (Path.refl r.hom)) :
    IsBoxCell l r r (𝟙 ((Hom.functor r.read).obj x 0)) :=
  ⟨Path.refl _, h, by rw [Frame.cell_refl]; rfl⟩

theorem IsBoxCell.mul {c : (Hom.functor r.read).obj x 0 ⟶ (Hom.functor r'.read).obj x 0}
    {d : (Hom.functor s.read).obj x 0 ⟶ (Hom.functor s'.read).obj x 0}
    (hc : IsBoxCell l r r' c) (hd : IsBoxCell l' s s' d) (h₁ : ∀ i, l i = none ∨ l' i = none)
    (h₂ : ∀ i i' b, l i = some b → l' i' = some b → i < i') (hrs : Apart r s)
    (hrs' : Apart r' s') :
    IsBoxCell (fun i => l i <|> l' i) (F.product.mul r s hrs) (F.product.mul r' s' hrs')
      ((F.product.tensor.map c).app ((Hom.functor s.read).obj x 0) ≫
        (F.product.tensor.obj ((Hom.functor r'.read).obj x 0)).map d) := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  obtain ⟨δ, hδ, rfl⟩ := hd
  have e (t) : (fun j => IsOperadic.path₂ γ δ j t) = ![γ t, δ t] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact ⟨F.product.mulPath hrs hrs' γ δ, hγ.mul hδ h₁ h₂ _ fun t => congrArg
    (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 2) f ≫ mulMap.toHom) (e t),
    F.product.cellApp_cell_mul hrs hrs' γ δ x⟩

end FactorizationHomology.DiskRecognition.DiskFrame

end
