/-
The coordinates of configurations inside several discs, read in a value on one disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateNumbering
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons

/-!
# Coordinates read in a value on one disc

When the values of a cocone of the half plane at the configurations in the whole disc compare with
other values there, the coordinates of a configuration inside several discs are those values at
the small discs inside each, numbered, and the operations on the coordinates are the operations of
these values in the disc they touch.

## Main definitions

* `HalfPlane.coordTo`: a coordinate in the compared value.

## Main results

* `coordTo_natural`, `coordTo_map`, `coordTo_trans`, `coordTo_relabel`, `coordTo_fuse`,
  `coordTo_fuse_of_ne`, `coordTo_unit`, `coordTo_unit_of_ne`.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE vF uF

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {E₁ : Type uF} [Category.{vF} E₁] {σ : DiscCocone k A E orientation}
  {V₁ : DiscSystem.Value (DiscSystem.conf 1) A E₁} {O₁ : DiscSystem.Ops V₁} {Φ : E ⥤ E₁}
  (κ : DiscSystem.Comparison (wholeCocone σ).ops O₁ (DiscSystem.Map.id _) Φ) {n m r s : ℕ}

/-- The comparison at one configuration in the whole disc. -/
def compareAt (c : DiscConfiguration m 1) (Y : Fin m → A) :
    Φ.obj ((wholeCocone σ).value.obj c Y) ≅ V₁.obj c Y :=
  κ.isoAt c Y

theorem map_cast_compareAt {c c' : DiscConfiguration m 1} {Y Y' : Fin m → A} (hc : c = c')
    (hY : Y = Y') : Φ.map ((wholeCocone σ).value.cast hc hY).hom ≫ (compareAt κ c' Y').hom =
      (compareAt κ c Y).hom ≫ (V₁.cast hc hY).hom := by
  subst hc hY
  simp [DiscSystem.Value.cast]

omit [Preadditive E] in
/-- A composite under a functor, one factor at a time. -/
theorem map_comp_compare {a b c d : E} {p q r : E₁} {f : a ⟶ b} {g : b ⟶ c} {g' : a ⟶ d}
    {h : d ⟶ c} {v : Φ.obj c ⟶ p} {v' : Φ.obj d ⟶ q} {t : q ⟶ p} (u : p ⟶ r)
    (e₁ : f ≫ g = g' ≫ h) (e₂ : Φ.map h ≫ v = v' ≫ t) :
    Φ.map f ≫ Φ.map g ≫ v ≫ u = Φ.map g' ≫ v' ≫ t ≫ u := by
  rw [← Functor.map_comp_assoc, e₁, Functor.map_comp_assoc, reassoc_of% e₂]

omit [Preadditive E] in
/-- Three composable morphisms under a functor, one at a time. -/
theorem map_comp_compare_three {a b c d : E} {p q r t : E₁} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {va : Φ.obj a ⟶ p} {vb : Φ.obj b ⟶ q} {vc : Φ.obj c ⟶ r} {vd : Φ.obj d ⟶ t} {f' : p ⟶ q}
    {g' : q ⟶ r} {h' : r ⟶ t} (ef : Φ.map f ≫ vb = va ≫ f') (eg : Φ.map g ≫ vc = vb ≫ g')
    (eh : Φ.map h ≫ vd = vc ≫ h') : Φ.map (f ≫ g ≫ h) ≫ vd = va ≫ f' ≫ g' ≫ h' := by
  simp only [Functor.map_comp, Category.assoc]
  rw [eh, reassoc_of% eg, reassoc_of% ef]

/-- A coordinate, in the compared value. -/
def coordTo (d : DiscConfiguration r n) {i : Fin n} (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i)
    (X : Fin r → A) :
    Φ.obj (((coordValue σ n r).obj ⟨d⟩).obj X i) ≅ V₁.obj (subConfig d ν) fun a => X (ν a).1 :=
  Φ.mapIso (coordAt σ d ν X) ≪≫ compareAt κ (subConfig d ν) fun a => X (ν a).1

/-- A morphism of coordinates, read in the compared value. -/
theorem map_coordTo {d : DiscConfiguration r n} {d' : DiscConfiguration s n} {i : Fin n} {m' : ℕ}
    {ν : Fin m ≃ Fibre (Mor.ofConfig d).index i} {μ : Fin m' ≃ Fibre (Mor.ofConfig d').index i}
    {X : Fin r → A} {X' : Fin s → A}
    {f : ((coordValue σ n s).obj ⟨d'⟩).obj X' i ⟶ ((coordValue σ n r).obj ⟨d⟩).obj X i}
    {h : (wholeCocone σ).value.obj (subConfig d' μ) (fun a => X' (μ a).1) ⟶
      (wholeCocone σ).value.obj (subConfig d ν) fun a => X (ν a).1}
    {t : V₁.obj (subConfig d' μ) (fun a => X' (μ a).1) ⟶
      V₁.obj (subConfig d ν) fun a => X (ν a).1}
    (e₁ : f ≫ (coordAt σ d ν X).hom = (coordAt σ d' μ X').hom ≫ h)
    (e₂ : Φ.map h ≫ (compareAt κ _ _).hom = (compareAt κ _ _).hom ≫ t) :
    Φ.map f ≫ (coordTo κ d ν X).hom = (coordTo κ d' μ X').hom ≫ t := by
  simp only [coordTo, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  simpa using map_comp_compare (𝟙 _) e₁ e₂

/-- Coordinates are natural in the labels. -/
theorem coordTo_natural (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) {X Y : Fin r → A} (φ : X ⟶ Y) :
    Φ.map (((coordValue σ n r).obj ⟨d⟩).map φ i) ≫ (coordTo κ d ν Y).hom =
      (coordTo κ d ν X).hom ≫ ((V₁ m).obj ⟨subConfig d ν⟩).map fun a => φ (ν a).1 :=
  map_coordTo κ (coordAt_natural σ d ν φ) (((κ.app m).hom.app ⟨subConfig d ν⟩).naturality _)

/-- Coordinates are natural along paths of configurations. -/
theorem coordTo_map {d d' : DiscConfiguration r n} (P : Path d d') {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (ν' : Fin m ≃ Fibre (Mor.ofConfig d').index i)
    (hν : ∀ a, (ν a).1 = (ν' a).1) (X : Fin r → A) :
    Φ.map (((coordValue σ n r).map (X := ⟨d⟩) (Y := ⟨d'⟩)
        (Path.Homotopic.Quotient.mk P)).app X i) ≫ (coordTo κ d' ν' X).hom =
      (coordTo κ d ν X).hom ≫ (V₁.transport (subPath P ν ν' hν) fun a => X (ν a).1).hom ≫
        (V₁.cast rfl (funext fun a => congrArg X (hν a))).hom := by
  have h : Φ.map ((wholeCocone σ).value.transport (subPath P ν ν' hν) fun a => X (ν a).1).hom ≫
      (compareAt κ (subConfig d' ν') fun a => X (ν a).1).hom =
      (compareAt κ (subConfig d ν) fun a => X (ν a).1).hom ≫
        (V₁.transport ((subPath P ν ν' hν).map
          ((DiscSystem.Map.id (DiscSystem.conf 1)).toMap m).continuous) fun a => X (ν a).1).hom :=
    congr_app ((κ.app m).hom.naturality (X := ⟨subConfig d ν⟩) (Y := ⟨subConfig d' ν'⟩)
      (Path.Homotopic.Quotient.mk (subPath P ν ν' hν))) _
  refine map_coordTo κ (coordAt_map σ P ν ν' hν X) ?_
  rw [Functor.map_comp, Category.assoc, map_cast_compareAt, reassoc_of% h]
  exact Category.assoc _ _ _

/-- A coordinate at a changed numbering, renumbered. -/
theorem coordTo_trans (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (π : Equiv.Perm (Fin m)) (X : Fin r → A) :
    (coordTo κ d (π.trans ν) X).hom ≫ (V₁.cast (subConfig_trans d ν π) rfl).hom ≫
        (O₁.relabelAt π (subConfig d ν) fun a => X (ν a).1).hom =
      (coordTo κ d ν X).hom := by
  have h : Φ.map ((wholeCocone σ).ops.relabelAt π (subConfig d ν) fun a => X (ν a).1).hom ≫
      (compareAt κ (subConfig d ν) fun a => X (ν a).1).hom =
      (compareAt κ _ _).hom ≫ 𝟙 _ ≫ (O₁.relabelAt π (subConfig d ν) fun a => X (ν a).1).hom :=
    κ.relabel_comm π (subConfig d ν) fun a => X (ν a).1
  rw [Category.id_comp] at h
  simp only [coordTo, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← coordAt_trans σ d ν π X]
  simp only [Functor.map_comp, Category.assoc]
  refine whisker_eq _ (Eq.symm ?_)
  exact (eq_whisker (Φ.map_comp _ _) _).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ h).trans ((reassoc_of% (map_cast_compareAt κ (subConfig_trans d ν π) rfl)) _)))

/-- Renumbering is a cast. -/
theorem coordTo_relabel (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) {i : Fin n}
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (h : ∀ a, τ (μ a).1 = (ν a).1)
    (X : Fin r → A) (hX : (fun a => (X ∘ τ) (μ a).1) = fun a => X (ν a).1) :
    Φ.map (((coordOps σ n).relabelAt τ d X).hom i) ≫ (coordTo κ d ν X).hom =
      (coordTo κ (compConfig (DiscConfiguration.relabel τ) d) μ (X ∘ τ)).hom ≫
        (V₁.cast (subConfig_relabel τ d μ ν h) hX).hom :=
  map_coordTo κ (coordOps_relabel σ τ d μ ν h X (subConfig_relabel τ d μ ν h) hX)
    (map_cast_compareAt κ _ _)

/-- In the disc of the split disc, splitting is that of the compared value. -/
theorem coordTo_fuse (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin (r + 2) → A)
    (hX : (DiscTuple.merge A s).obj
        (fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1) =
      fun a => (DiscTuple.merge A r).obj X (firstNumbering r (Mor.ofConfig d).index i h ν a).1) :
    Φ.map (((coordOps σ n).fuseAt d X).hom i) ≫
        (coordTo κ d (firstNumbering r (Mor.ofConfig d).index i h ν)
          ((DiscTuple.merge A r).obj X)).hom =
      (coordTo κ (compConfig (DiscConfiguration.pair r) d)
          (pairNumbering r (Mor.ofConfig d).index i h ν) X).hom ≫
        (V₁.cast (subConfig_pair d h ν) rfl).hom ≫
        (O₁.fuseAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
          fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1).hom ≫
        (V₁.cast rfl hX).hom := by
  let c := subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν)
  let Y : Fin (s + 2) → A := fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1
  have hf : Φ.map ((wholeCocone σ).ops.fuseAt c Y).hom ≫
      (compareAt κ c ((DiscTuple.merge A s).obj Y)).hom =
      (compareAt κ _ Y).hom ≫ 𝟙 _ ≫ (O₁.fuseAt c Y).hom :=
    κ.fuse_comm c Y
  rw [Category.id_comp] at hf
  exact map_coordTo κ (coordOps_fuse σ d h ν X (subConfig_pair d h ν) hX)
    (map_comp_compare_three (map_cast_compareAt κ _ _) hf (map_cast_compareAt κ rfl hX))

/-- Away from the disc of the split disc, splitting is a cast. -/
theorem coordTo_fuse_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1 = (ν a).1.succ)
    (X : Fin (r + 2) → A)
    (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.merge A r).obj X (ν a).1) :
    Φ.map (((coordOps σ n).fuseAt d X).hom i) ≫
        (coordTo κ d ν ((DiscTuple.merge A r).obj X)).hom =
      (coordTo κ (compConfig (DiscConfiguration.pair r) d) μ X).hom ≫
        (V₁.cast (subConfig_pair_of_ne d μ ν h hμ) hX).hom :=
  map_coordTo κ (coordOps_fuse_of_ne σ d h μ ν hμ X (subConfig_pair_of_ne d μ ν h hμ) hX)
    (map_cast_compareAt κ _ _)

/-- In the disc of the forgotten disc, forgetting is that of the compared value. -/
theorem coordTo_unit (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin r → A)
    (hX : (DiscTuple.addUnit A s).obj
        (fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1) =
      fun a => (DiscTuple.addUnit A r).obj X (firstNumbering r (Mor.ofConfig d).index i h ν a).1) :
    Φ.map (((coordOps σ n).unitAt d X).hom i) ≫
        (coordTo κ d (firstNumbering r (Mor.ofConfig d).index i h ν)
          ((DiscTuple.addUnit A r).obj X)).hom =
      (coordTo κ (compConfig (DiscConfiguration.drop r) d)
          (dropNumbering r (Mor.ofConfig d).index i ν) X).hom ≫
        (V₁.cast (subConfig_drop d h ν) rfl).hom ≫
        (O₁.unitAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
          fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1).hom ≫
        (V₁.cast rfl hX).hom := by
  let c := subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν)
  let Y : Fin s → A := fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1
  have hf : Φ.map ((wholeCocone σ).ops.unitAt c Y).hom ≫
      (compareAt κ c ((DiscTuple.addUnit A s).obj Y)).hom =
      (compareAt κ _ Y).hom ≫ 𝟙 _ ≫ (O₁.unitAt c Y).hom :=
    κ.unit_comm c Y
  rw [Category.id_comp] at hf
  exact map_coordTo κ (coordOps_unit σ d h ν X (subConfig_drop d h ν) hX)
    (map_comp_compare_three (map_cast_compareAt κ _ _) hf (map_cast_compareAt κ rfl hX))

/-- Away from the disc of the forgotten disc, forgetting is a cast. -/
theorem coordTo_unit_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1.succ = (ν a).1)
    (X : Fin r → A)
    (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.addUnit A r).obj X (ν a).1) :
    Φ.map (((coordOps σ n).unitAt d X).hom i) ≫
        (coordTo κ d ν ((DiscTuple.addUnit A r).obj X)).hom =
      (coordTo κ (compConfig (DiscConfiguration.drop r) d) μ X).hom ≫
        (V₁.cast (subConfig_drop_of_ne d μ ν hμ) hX).hom :=
  map_coordTo κ (coordOps_unit_of_ne σ d h μ ν hμ X (subConfig_drop_of_ne d μ ν hμ) hX)
    (map_cast_compareAt κ _ _)

end FactorizationHomology.Bridge.HalfPlane

end
