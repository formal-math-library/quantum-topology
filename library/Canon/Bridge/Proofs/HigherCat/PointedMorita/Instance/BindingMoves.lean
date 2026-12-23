import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathTensor
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingData

/-!
# Binding data moved along two paths

Binding data of an arrow between a pair and a point give binding data of the arrow preceded, or
followed, by images of two paths, whose corner arrow is followed by the tensor product of two
paths.

## Main results

* `HigherCat.PointedMorita.BindingData.exists_moveLeft_tenM`
* `HigherCat.PointedMorita.BindingData.exists_moveRight_tenM`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.BindingData

open SquareData

variable {E₀ E : WeakCalculus.{u}} {V : E₀.Hom E} {e : E.Mor 0} {X₁ X₂ Y₁ Y₂ X Z : E₀.Ob 0}
  {f₁ f₂ : E.Mor 0}

/-- Binding data of the same arrow between equal points. -/
theorem exists_of_eq {C₀ C : SquareData.{u}} {U : C₀.Hom C} {d : C.Mor 0} {A B A' B' : C₀.Ob 0}
    (L : BindingData U d A B) (hX : A = A') (hZ : B = B') :
    ∃ L' : BindingData U d A' B', L'.E = L.E ∧ L'.p = L.p ∧ L'.o = L.o := by
  subst hX hZ
  exact ⟨L, rfl, rfl, rfl⟩

/-- Binding data of equal arrows. -/
theorem exists_of_arrow_eq {C₀ C : SquareData.{u}} {U : C₀.Hom C} {d e' : C.Mor 0} {A B : C₀.Ob 0}
    (L : BindingData U d A B) (he : d = e') :
    ∃ L' : BindingData U e' A B, L'.E = L.E ∧ L'.p = L.p ∧ L'.o = L.o := by
  subst he
  exact ⟨L, rfl, rfl, rfl⟩

/-- **Binding data preceded by two paths.** -/
theorem exists_moveLeft_tenM (hV : Function.Injective (V.ob : E₀.Ob 0 → E.Ob 0))
    (hpaths : ∀ f : E₀.Mor 0, E₀.IsPath f) (L : BindingData V.toHom e (E₀.ten X₁ X₂) Z)
    (es : E.src e = V.ob (E₀.ten X₁ X₂)) (et : E.tgt e = V.ob Z)
    (h₁ : ∃ a, V.mor a = f₁) (h₂ : ∃ a, V.mor a = f₂)
    (s₁ : E.src f₁ = V.ob Y₁) (t₁ : E.tgt f₁ = V.ob X₁)
    (s₂ : E.src f₂ = V.ob Y₂) (t₂ : E.tgt f₂ = V.ob X₂) (h : E.tgt (E.tenM f₁ f₂) = E.src e) :
    ∃ (L' : BindingData V.toHom (E.comp (E.tenM f₁ f₂) e h) (E₀.ten Y₁ Y₂) Z)
      (b₁ b₂ : E₀.Mor 0), L'.E = L.E ∧ E₀.src b₁ = X₁ ∧ E₀.tgt b₁ = Y₁ ∧ E₀.src b₂ = X₂ ∧
        E₀.tgt b₂ = Y₂ ∧ ∀ k, L'.p = E₀.comp L.p (E₀.tenM b₁ b₂) k := by
  obtain ⟨a₁, rfl⟩ := h₁
  obtain ⟨a₂, rfl⟩ := h₂
  obtain rfl : E₀.src a₁ = Y₁ := hV ((V.src_mor a₁).symm.trans s₁)
  obtain rfl : E₀.tgt a₁ = X₁ := hV ((V.tgt_mor a₁).symm.trans t₁)
  obtain rfl : E₀.src a₂ = Y₂ := hV ((V.src_mor a₂).symm.trans s₂)
  obtain rfl : E₀.tgt a₂ = X₂ := hV ((V.tgt_mor a₂).symm.trans t₂)
  have hu := E₀.isPath_tenM (hpaths a₁) (hpaths a₂)
  have k : E.tgt (V.mor (E₀.tenM a₁ a₂)) = E.src e := by rw [V.tgt_mor, E₀.tgt_tenM, es]
  obtain ⟨L', hE, hp, -⟩ := exists_of_eq (L.moveLeft hu (E₀.tgt_tenM a₁ a₂) es et k)
    (A' := E₀.ten (E₀.src a₁) (E₀.src a₂)) (B' := Z)
    ((WeakCalculus.tgt_symmPath hu).trans (E₀.src_tenM a₁ a₂)) (E₀.tgt_one Z)
  refine ⟨(congrArg (fun d => BindingData V.toHom d (E₀.ten (E₀.src a₁) (E₀.src a₂)) Z)
    (E.comp_congr (V.mor_tenM a₁ a₂) rfl k)) ▸ L', E₀.symmPath (hpaths a₁),
    E₀.symmPath (hpaths a₂), ?_, WeakCalculus.src_symmPath _, WeakCalculus.tgt_symmPath _,
    WeakCalculus.src_symmPath _, WeakCalculus.tgt_symmPath _, fun k' => ?_⟩
  · generalize E.comp_congr (V.mor_tenM a₁ a₂) rfl k = eq
    revert eq
    generalize E.comp (E.tenM (V.mor a₁) (V.mor a₂)) e h = d
    rintro rfl
    exact hE
  · refine Eq.trans ?_ (hp.trans (E₀.comp_congr rfl
      (WeakCalculus.symmPath_tenM (hpaths a₁) (hpaths a₂)) _))
    generalize E.comp_congr (V.mor_tenM a₁ a₂) rfl k = eq
    revert eq
    generalize E.comp (E.tenM (V.mor a₁) (V.mor a₂)) e h = d
    rintro rfl
    rfl

/-- **Binding data followed by two paths.** -/
theorem exists_moveRight_tenM (hV : Function.Injective (V.ob : E₀.Ob 0 → E.Ob 0))
    (L : BindingData V.toHom e X (E₀.ten X₁ X₂)) (es : E.src e = V.ob X)
    (h₁ : ∃ a, V.mor a = f₁) (h₂ : ∃ a, V.mor a = f₂)
    (s₁ : E.src f₁ = V.ob X₁) (t₁ : E.tgt f₁ = V.ob Y₁)
    (s₂ : E.src f₂ = V.ob X₂) (t₂ : E.tgt f₂ = V.ob Y₂) (h : E.tgt e = E.src (E.tenM f₁ f₂)) :
    ∃ (L' : BindingData V.toHom (E.comp e (E.tenM f₁ f₂) h) X (E₀.ten Y₁ Y₂))
      (b₁ b₂ : E₀.Mor 0), L'.E = L.E ∧ E₀.src b₁ = X₁ ∧ E₀.tgt b₁ = Y₁ ∧ E₀.src b₂ = X₂ ∧
        E₀.tgt b₂ = Y₂ ∧ ∀ k, L'.o = E₀.comp L.o (E₀.tenM b₁ b₂) k := by
  obtain ⟨a₁, rfl⟩ := h₁
  obtain ⟨a₂, rfl⟩ := h₂
  obtain rfl : E₀.src a₁ = X₁ := hV ((V.src_mor a₁).symm.trans s₁)
  obtain rfl : E₀.tgt a₁ = Y₁ := hV ((V.tgt_mor a₁).symm.trans t₁)
  obtain rfl : E₀.src a₂ = X₂ := hV ((V.src_mor a₂).symm.trans s₂)
  obtain rfl : E₀.tgt a₂ = Y₂ := hV ((V.tgt_mor a₂).symm.trans t₂)
  have k : E.tgt e = E.src (V.mor (E₀.tenM a₁ a₂)) := by rw [V.mor_tenM, h]
  obtain ⟨L', hE, -, ho⟩ := exists_of_eq (L.moveRight (E₀.src_tenM a₁ a₂) es k)
    (A' := X) (B' := E₀.ten (E₀.tgt a₁) (E₀.tgt a₂)) (E₀.tgt_one X) (E₀.tgt_tenM a₁ a₂)
  refine ⟨(congrArg (fun d => BindingData V.toHom d X (E₀.ten (E₀.tgt a₁) (E₀.tgt a₂)))
    (E.comp_congr rfl (V.mor_tenM a₁ a₂) k)) ▸ L', a₁, a₂, ?_, rfl, rfl, rfl, rfl, fun k' => ?_⟩
  · generalize E.comp_congr rfl (V.mor_tenM a₁ a₂) k = eq
    revert eq
    generalize E.comp e (E.tenM (V.mor a₁) (V.mor a₂)) h = d
    rintro rfl
    exact hE
  · refine Eq.trans ?_ ho
    generalize E.comp_congr rfl (V.mor_tenM a₁ a₂) k = eq
    revert eq
    generalize E.comp e (E.tenM (V.mor a₁) (V.mor a₂)) h = d
    rintro rfl
    rfl

end HigherCat.PointedMorita.BindingData
