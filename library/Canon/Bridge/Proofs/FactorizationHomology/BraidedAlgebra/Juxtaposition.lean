/-
Values made by juxtaposing values inside the discs of a family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateComparison

/-!
# Juxtaposed values

The values inside a family of discs are juxtaposed when a functor of several variables makes them
from the values inside each disc, for one numbering of the smaller discs of each, and the
operations act inside the disc they touch, up to renumbering, and leave the others.

## Main definitions

* `HalfPlane.renumberAt`: the values inside one disc at two numberings.
* `HalfPlane.Juxtaposition`: juxtaposed values with their operations.

## Main results

* `HalfPlane.coordTo_renumberAt`: compared coordinates at two numberings.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe uT uA vA u₁ v₁ uE vE uF vF w

section Renumber

variable {A : Type uA} [Category.{vA} A] [MonoidalCategory A] {E₁ : Type u₁} [Category.{v₁} E₁]
  {V₁ : DiscSystem.Value (DiscSystem.conf 1) A E₁} (O₁ : DiscSystem.Ops V₁) {m n r : ℕ}
  (d : DiscConfiguration r n) {i : Fin n}

omit [Category.{vA} A] [MonoidalCategory A] in
/-- The labels at two numberings are renumbered. -/
theorem label_renumber (μ ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    (fun a => X (μ a).1) = (fun a => X (ν a).1) ∘ (μ.trans ν.symm) :=
  funext fun _ => congrArg (fun j => X j.1) (ν.apply_symm_apply _).symm

/-- The values inside one disc at two numberings of the same length. -/
def renumberPerm (μ ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    V₁.obj (subConfig d μ) (fun a => X (μ a).1) ≅ V₁.obj (subConfig d ν) fun a => X (ν a).1 :=
  V₁.cast ((congrArg (subConfig d) (show μ = (μ.trans ν.symm).trans ν by
      rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl])).trans
    (subConfig_trans d ν (μ.trans ν.symm))) (label_renumber d μ ν X) ≪≫
    O₁.relabelAt (μ.trans ν.symm) (subConfig d ν) fun a => X (ν a).1

/-- The values inside one disc at the chosen numbering and at another. -/
def renumberAt (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    V₁.obj (subConfig d (numbering _)) (fun a => X (numbering (Fibre _ i) a).1) ≅
      V₁.obj (subConfig d ν) fun a => X (ν a).1 :=
  (Fin.equiv_iff_eq.1 ⟨(numbering _).trans ν.symm⟩ :
    Nat.card (Fibre (Mor.ofConfig d).index i) = m).rec
    (motive := fun m _ => ∀ ν : Fin m ≃ Fibre (Mor.ofConfig d).index i,
      V₁.obj (subConfig d (numbering _)) (fun a => X (numbering (Fibre _ i) a).1) ≅
        V₁.obj (subConfig d ν) fun a => X (ν a).1)
    (fun ν => renumberPerm O₁ d (numbering _) ν X) ν

theorem renumberAt_eq (ν : Fin _ ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    renumberAt O₁ d ν X = renumberPerm O₁ d (numbering _) ν X :=
  rfl

end Renumber

section Coordinates

variable {k : Type w} [CommRing k] {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E] {E₁ : Type u₁} [Category.{v₁} E₁]
  {σ : DiscCocone k A E orientation}
  {V₁ : DiscSystem.Value (DiscSystem.conf 1) A E₁} {O₁ : DiscSystem.Ops V₁} {Φ : E ⥤ E₁}
  (κ : DiscSystem.Comparison (wholeCocone σ).ops O₁ (DiscSystem.Map.id _) Φ) {m n r : ℕ}

/-- A compared coordinate at the chosen numbering, renumbered, is that at the other. -/
theorem coordTo_renumberAt (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    (coordTo κ d (numbering _) X).hom ≫ (renumberAt O₁ d ν X).hom = (coordTo κ d ν X).hom := by
  obtain rfl : m = Nat.card (Fibre (Mor.ofConfig d).index i) :=
    Fin.equiv_iff_eq.1 ⟨ν.trans (numbering _).symm⟩
  rw [renumberAt_eq]
  let π := (numbering (Fibre (Mor.ofConfig d).index i)).trans ν.symm
  have h : π.trans ν = numbering (Fibre (Mor.ofConfig d).index i) := by
    rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  have key : ∀ (μ : Fin _ ≃ Fibre (Mor.ofConfig d).index i) (e : π.trans ν = μ)
      (he : subConfig d μ = compConfig (DiscConfiguration.relabel π) (subConfig d ν))
      (hX : (fun a => X (μ a).1) = (fun a => X (ν a).1) ∘ π),
      (coordTo κ d μ X).hom ≫ (V₁.cast he hX).hom ≫
        (O₁.relabelAt π (subConfig d ν) fun a => X (ν a).1).hom = (coordTo κ d ν X).hom := by
    rintro μ rfl he hX
    exact coordTo_trans κ d ν π X
  exact key _ h _ _

end Coordinates

section Juxtaposed

variable {T : DiscSystem.{uT}} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {C : Type uF} [Category.{vF} C] {C₁ : Type u₁} [Category.{v₁} C₁]

/-- Values inside a family made by juxtaposition of the values inside each of its discs. -/
structure Juxtaposition {v : DiscSystem.Value T A C} (O : DiscSystem.Ops v)
    {w₁ : DiscSystem.Value (DiscSystem.conf 1) A C₁} (O₁ : DiscSystem.Ops w₁) {n : ℕ}
    (y : T.Y n) (J : (Fin n → C₁) ⥤ C) where
  /-- The values are juxtaposed. -/
  iso : ∀ {r : ℕ} (d : DiscConfiguration r n) (X : Fin r → A),
    J.obj (fun i => w₁.obj (subConfig d (numbering _))
      fun a => X (numbering (Fibre (Mor.ofConfig d).index i) a).1) ≅ v.obj (T.pre d y) X
  natural : ∀ {r : ℕ} (d : DiscConfiguration r n) {X Y : Fin r → A} (φ : X ⟶ Y),
    J.map (fun i => ((w₁ _).obj ⟨subConfig d (numbering _)⟩).map
        fun a => φ (numbering (Fibre (Mor.ofConfig d).index i) a).1) ≫ (iso d Y).hom =
      (iso d X).hom ≫ ((v r).obj ⟨T.pre d y⟩).map φ
  transport : ∀ {r : ℕ} {d d' : DiscConfiguration r n} (P : Path d d') (X : Fin r → A)
    (t : (fun i => w₁.obj (subConfig d (numbering _))
        fun a => X (numbering (Fibre (Mor.ofConfig d).index i) a).1) ⟶
      fun i => w₁.obj (subConfig d' (numbering _))
        fun a => X (numbering (Fibre (Mor.ofConfig d').index i) a).1),
    (∀ (i : Fin n) {m : ℕ} (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i)
      (ν' : Fin m ≃ Fibre (Mor.ofConfig d').index i) (hν : ∀ a, (ν a).1 = (ν' a).1),
        t i ≫ (renumberAt O₁ d' ν' X).hom =
          (renumberAt O₁ d ν X).hom ≫
            (w₁.transport (subPath P ν ν' hν) fun a => X (ν a).1).hom ≫
              (w₁.cast rfl (funext fun a => congrArg X (hν a))).hom) →
      J.map t ≫ (iso d' X).hom = (iso d X).hom ≫
        (v.transport (P.map ((T.orbitMap y).toMap r).continuous) X).hom
  relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) (X : Fin r → A)
    (t : (fun i => w₁.obj (subConfig (compConfig (DiscConfiguration.relabel τ) d) (numbering _))
        fun a => (X ∘ τ) (numbering (Fibre
          (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i) a).1) ⟶
      fun i => w₁.obj (subConfig d (numbering _))
        fun a => X (numbering (Fibre (Mor.ofConfig d).index i) a).1),
    (∀ (i : Fin n) {m : ℕ}
      (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i)
      (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (h : ∀ a, τ (μ a).1 = (ν a).1),
        t i ≫ (renumberAt O₁ d ν X).hom = (renumberAt O₁ _ μ (X ∘ τ)).hom ≫
          (w₁.cast (subConfig_relabel τ d μ ν h) (funext fun a => congrArg X (h a))).hom) →
      J.map t ≫ (iso d X).hom = (iso _ (X ∘ τ)).hom ≫
        (v.cast (T.pre_pre (DiscConfiguration.relabel τ) d y).symm rfl).hom ≫
          (O.relabelAt τ (T.pre d y) X).hom
  fuse : ∀ {r : ℕ} (d : DiscConfiguration (r + 1) n) (X : Fin (r + 2) → A)
    (t : (fun i => w₁.obj (subConfig (compConfig (DiscConfiguration.pair r) d) (numbering _))
        fun a => X (numbering (Fibre
          (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i) a).1) ⟶
      fun i => w₁.obj (subConfig d (numbering _))
        fun a => (DiscTuple.merge A r).obj X (numbering (Fibre (Mor.ofConfig d).index i) a).1),
    (∀ (i : Fin n) (h : (Mor.ofConfig d).index 0 = some i) {s : ℕ}
      (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i})
      (hX : (DiscTuple.merge A s).obj
          (fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1) =
        fun a => (DiscTuple.merge A r).obj X
          (firstNumbering r (Mor.ofConfig d).index i h ν a).1),
        t i ≫ (renumberAt O₁ d (firstNumbering r (Mor.ofConfig d).index i h ν)
            ((DiscTuple.merge A r).obj X)).hom =
          (renumberAt O₁ (compConfig (DiscConfiguration.pair r) d)
              (pairNumbering r (Mor.ofConfig d).index i h ν) X).hom ≫
            (w₁.cast (subConfig_pair d h ν) rfl).hom ≫
            (O₁.fuseAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
              fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1).hom ≫
            (w₁.cast rfl hX).hom) →
    (∀ (i : Fin n) (h : ¬(Mor.ofConfig d).index 0 = some i) {m : ℕ}
      (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i)
      (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1 = (ν a).1.succ)
      (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.merge A r).obj X (ν a).1),
        t i ≫ (renumberAt O₁ d ν ((DiscTuple.merge A r).obj X)).hom =
          (renumberAt O₁ (compConfig (DiscConfiguration.pair r) d) μ X).hom ≫
            (w₁.cast (subConfig_pair_of_ne d μ ν h hμ) hX).hom) →
      J.map t ≫ (iso d ((DiscTuple.merge A r).obj X)).hom = (iso _ X).hom ≫
        (v.cast (T.pre_pre (DiscConfiguration.pair r) d y).symm rfl).hom ≫
          (O.fuseAt (T.pre d y) X).hom
  unit : ∀ {r : ℕ} (d : DiscConfiguration (r + 1) n) (X : Fin r → A)
    (t : (fun i => w₁.obj (subConfig (compConfig (DiscConfiguration.drop r) d) (numbering _))
        fun a => X (numbering (Fibre
          (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i) a).1) ⟶
      fun i => w₁.obj (subConfig d (numbering _))
        fun a => (DiscTuple.addUnit A r).obj X (numbering (Fibre (Mor.ofConfig d).index i) a).1),
    (∀ (i : Fin n) (h : (Mor.ofConfig d).index 0 = some i) {s : ℕ}
      (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i})
      (hX : (DiscTuple.addUnit A s).obj
          (fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1) =
        fun a => (DiscTuple.addUnit A r).obj X
          (firstNumbering r (Mor.ofConfig d).index i h ν a).1),
        t i ≫ (renumberAt O₁ d (firstNumbering r (Mor.ofConfig d).index i h ν)
            ((DiscTuple.addUnit A r).obj X)).hom =
          (renumberAt O₁ (compConfig (DiscConfiguration.drop r) d)
              (dropNumbering r (Mor.ofConfig d).index i ν) X).hom ≫
            (w₁.cast (subConfig_drop d h ν) rfl).hom ≫
            (O₁.unitAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
              fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1).hom ≫
            (w₁.cast rfl hX).hom) →
    (∀ (i : Fin n) (_ : ¬(Mor.ofConfig d).index 0 = some i) {m : ℕ}
      (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i)
      (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1.succ = (ν a).1)
      (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.addUnit A r).obj X (ν a).1),
        t i ≫ (renumberAt O₁ d ν ((DiscTuple.addUnit A r).obj X)).hom =
          (renumberAt O₁ (compConfig (DiscConfiguration.drop r) d) μ X).hom ≫
            (w₁.cast (subConfig_drop_of_ne d μ ν hμ) hX).hom) →
      J.map t ≫ (iso d ((DiscTuple.addUnit A r).obj X)).hom = (iso _ X).hom ≫
        (v.cast (T.pre_pre (DiscConfiguration.drop r) d y).symm rfl).hom ≫
          (O.unitAt (T.pre d y) X).hom

end Juxtaposed

end FactorizationHomology.Bridge.HalfPlane

end
