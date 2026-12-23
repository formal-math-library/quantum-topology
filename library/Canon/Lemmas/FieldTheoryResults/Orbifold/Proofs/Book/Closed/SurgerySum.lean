/-
The surgery sum of `C_A` as the surgery sum of `C` on pipes.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Nonzero
import Canon.Lemmas.TensorCat.RibbonDualClass
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Anomaly
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotColourSum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Fusion

/-!
# The two surgery sums

The closed value in `C_A` of figures at the seam of a book is a surgery sum of traces of the
braid on slots coloured by duals of simple objects, followed by an operator `H` natural in the
objects at the slots.  When the Gauss sum of `C_A` is that of `C` divided by `c = φ⁴ tr ψ⁴`, it
is `φ⁴` to the number of components plus one times the surgery sum of `C` of the weighted traces
of the same operator on pipes with the beads of the weight.

## Main results

* `FieldTheoryResults.Orbifold.slotTrace_congr`: isomorphic colours have the same trace.
* `FieldTheoryResults.Orbifold.sum_slotTrace_rightDual`: the colours may be replaced by their duals.
* `FieldTheoryResults.Orbifold.anomalyFactor_sqrtDim`: the anomalies of the two theories agree.
* `FieldTheoryResults.Orbifold.sum_slotTrace_weightEndo`: the comparison without normalisation.
* `FieldTheoryResults.Orbifold.surgerySum_eq_pipeSum`: the comparison of the sums.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open ReshetikhinTuraev (surgeryFactor anomalyFactor)

universe v' u' w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- With identity beads isomorphic colours of the components have the same trace. -/
theorem slotTrace_congr {𝒞 : Type u} [Category.{v} 𝒞] {E : Type u'} [Category.{v'} E]
    {V : Type*} {n m : ℕ} (π : Equiv.Perm (Fin n)) (F : (Fin n → 𝒞) ⥤ E)
    (R : ∀ W : Fin n → 𝒞, F.obj (fun s => W (π s)) ⟶ F.obj W)
    (hR : ∀ {W W' : Fin n → 𝒞} (g : W ⟶ W'),
      R W ≫ F.map g = F.map (X := fun s => W (π s)) (Y := fun s => W' (π s)) (fun s => g (π s)) ≫
        R W')
    (tr : ∀ X : E, (X ⟶ X) → V)
    (htr : ∀ {X Y : E} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (comp : Fin n → Fin m) (base : Fin m → Fin n) (hπ : ∀ s, comp (π s) = comp s)
    {x x' : Fin m → 𝒞} (e : ∀ j, x j ≅ x' j) :
    slotTrace π F R tr comp base hπ (fun j => ⟨x j, 𝟙 (x j)⟩) =
      slotTrace π F R tr comp base hπ (fun j => ⟨x' j, 𝟙 (x' j)⟩) := by
  rw [slotTrace_id, slotTrace_id]
  let g : (fun s => x (comp s)) ⟶ fun s => x' (comp s) := fun s => (e (comp s)).hom
  let g' : (fun s => x' (comp s)) ⟶ fun s => x (comp s) := fun s => (e (comp s)).inv
  have hmove : ∀ {a b : Fin m → 𝒞} (f : ∀ j, a j ⟶ b j),
      F.map (X := fun s => a (comp s)) (Y := fun s => b (comp s)) (fun s => f (comp s)) ≫
          eqToHom (congrArg F.obj (funext fun s => congrArg b (hπ s).symm)) =
        eqToHom (congrArg F.obj (funext fun s => congrArg a (hπ s).symm)) ≫
          F.map (X := fun s => a (comp (π s))) (Y := fun s => b (comp (π s)))
            (fun s => f (comp (π s))) := fun {a b} f => by
    rw [← eqToHom_map F (funext fun s => congrArg b (hπ s).symm),
      ← eqToHom_map F (funext fun s => congrArg a (hπ s).symm), ← F.map_comp, ← F.map_comp]
    congr 1
    funext s
    simp only [Pi.comp_apply, Functor.eqToHom_proj]
    have h : ∀ {p q : Fin m} (h : p = q),
        f p ≫ eqToHom (congrArg b h) = eqToHom (congrArg a h) ≫ f q := fun {p q} h => by
      subst h
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact h (hπ s).symm
  have hid : F.map g ≫ F.map g' = 𝟙 (F.obj fun s => x (comp s)) := by
    rw [← F.map_comp]
    exact (congrArg F.map (funext fun s => (e (comp s)).hom_inv_id)).trans (F.map_id _)
  let t : F.obj (fun s => x (comp s)) ⟶ F.obj fun s => x (comp s) :=
    eqToHom (congrArg F.obj (funext fun s => congrArg x (hπ s).symm)) ≫ R fun s => x (comp s)
  change tr _ t = _
  have hloop := htr (F.map g') (t ≫ F.map g)
  rw [Category.assoc t, hid, Category.comp_id] at hloop
  refine hloop.symm.trans (congrArg (tr _) ?_)
  have h1 : R (fun s => x (comp s)) ≫ F.map g =
      F.map (X := fun s => x (comp (π s))) (Y := fun s => x' (comp (π s)))
        (fun s => g (π s)) ≫ R fun s => x' (comp s) := hR g
  simp only [t, Category.assoc]
  rw [h1, ← reassoc_of% hmove fun j => (e j).hom, ← Category.assoc (F.map g'), ← F.map_comp]
  exact (congrArg (· ≫ _) ((congrArg F.map (funext fun s => (e (comp s)).inv_hom_id)).trans
    (F.map_id _))).trans (Category.id_comp _)

section Duals

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The surgery sum of traces with identity beads does not change when every colour is replaced
by its dual. -/
theorem sum_slotTrace_rightDual [IsMultifusion k C] (hθ : TensorCat.IsRibbon θ)
    [Fintype (SimpleClass C)] {E : Type u'} [Category.{v'} E] {n m : ℕ}
    (π : Equiv.Perm (Fin n)) (F : (Fin n → C) ⥤ E)
    (R : ∀ W : Fin n → C, F.obj (fun s => W (π s)) ⟶ F.obj W)
    (hR : ∀ {W W' : Fin n → C} (g : W ⟶ W'),
      R W ≫ F.map g = F.map (X := fun s => W (π s)) (Y := fun s => W' (π s)) (fun s => g (π s)) ≫
        R W')
    (tr : ∀ X : E, (X ⟶ X) → k)
    (htr : ∀ {X Y : E} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (comp : Fin n → Fin m) (base : Fin m → Fin n) (hπ : ∀ s, comp (π s) = comp s) :
    ∑ x : Fin m → SimpleClass C, (∏ j, ribbonScalarDim k θ (x j).out) *
        slotTrace π F R tr comp base hπ (fun j => ⟨((x j).outᘁ : C), 𝟙 _⟩) =
      ∑ x : Fin m → SimpleClass C, (∏ j, ribbonScalarDim k θ (x j).out) *
        slotTrace π F R tr comp base hπ fun j => ⟨(x j).out, 𝟙 (x j).out⟩ := by
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ =>
    (SimpleClass.dual_involutive k (C := C)).toPerm) _ _ fun x => ?_
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ =>
      congrArg (endScalar k) (hθ.ribbonDim_dual_out k (x j)).symm)
    (slotTrace_congr π F R hR tr htr comp base hπ fun j =>
      (SimpleClass.nonempty_dual_out_iso k (x j) ((x j).outᘁ : C)).some.symm)

end Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- When the Gauss sum of `C_A` is that of `C` divided by `φ⁴ tr ψ⁴`, the anomalies of the two
theories agree. -/
theorem anomalyFactor_sqrtDim {r : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1)) (i : ℤ) :
    anomalyFactor k (orbifoldTwist D) (D.sqrtDim r) i = anomalyFactor k θ r i := by
  rw [anomalyFactor, anomalyFactor, sqrtDim, div_div, mul_comm, hg]

/-- **The sum over the colours of `C_A` is that over pipes**: for an operator `H` natural in
the objects at the slots, the weighted traces of pipes with the beads of the weight sum to
`(tr ψ⁴) ^ (m + 1)` times the sum of the traces in `C_A` at the dual colours. -/
theorem sum_slotTrace_weightEndo (hC : IsModular k θ) (hD : D.IsSimple)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D.CrossingObject)]
    (P : SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ P a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ P a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (comp : Fin n → Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, comp ((Braid.strandPerm w).symm s) = comp s) (hbase : ∀ j, comp (base j) = j)
    (hcycle : ∀ s, Equiv.Perm.SameCycle (Braid.strandPerm w).symm (base (comp s)) s)
    (H : ∀ W : Fin n → D.CrossingObject, slotsObj W ⟶ slotsObj W)
    (hH : ∀ {W W' : Fin n → D.CrossingObject} (g : ∀ s, W s ⟶ W' s),
      H W ≫ slotsMap g = slotsMap g ≫ H W') :
    ∑ col : Fin m → SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
        slotTrace (Braid.strandPerm w).symm (slotsFunctor (C := D.CrossingObject) n)
          (fun W => slotBraid w W ≫ H W)
          (fun X f => endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq))) comp base hπ
          (fun j => ⟨P (col j), weightEndo (φ (col j))⟩) =
      endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ^ (m + 1) *
        ∑ x : Fin m → SimpleClass D.CrossingObject,
          (∏ j, ribbonScalarDim k (orbifoldTwist D) (x j).out) *
            endScalar k (ribbonTrace (orbifoldTwist D)
              (eqToHom (congrArg slotsObj (funext fun s =>
                  congrArg (fun j => ((x j).outᘁ : D.CrossingObject)) (hπ s).symm)) ≫
                slotBraid w (fun s => ((x (comp s)).outᘁ : D.CrossingObject)) ≫
                H fun s => ((x (comp s)).outᘁ : D.CrossingObject))) := by
  classical
  have := CrossingObject.monoidalPreadditive (D := D)
  have := CrossingObject.monoidalLinear (D := D)
  have := isFusion_crossingObject D hD
  let R : ∀ W : Fin n → D.CrossingObject,
      (slotsFunctor n).obj (fun s => W ((Braid.strandPerm w).symm s)) ⟶ (slotsFunctor n).obj W :=
    fun W => slotBraid w W ≫ H W
  have hR : ∀ {W W' : Fin n → D.CrossingObject} (g : W ⟶ W'),
      R W ≫ (slotsFunctor n).map g =
        (slotsFunctor n).map (X := fun s => W ((Braid.strandPerm w).symm s))
          (Y := fun s => W' ((Braid.strandPerm w).symm s))
          (fun s => g ((Braid.strandPerm w).symm s)) ≫ R W' := fun {W W'} g => by
    change (slotBraid w W ≫ H W) ≫ slotsMap g = slotsMap _ ≫ slotBraid w W' ≫ H W'
    rw [Category.assoc, hH, ← Category.assoc, slotBraid_naturality w g, Category.assoc]
  let tC : ∀ X : D.CrossingObject, (X ⟶ X) → k :=
    fun X f => endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq))
  let tA : ∀ X : D.CrossingObject, (X ⟶ X) → k :=
    fun _ f => endScalar k (ribbonTrace (orbifoldTwist D) f)
  let t := endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))
  have htC : ∀ {X Y : D.CrossingObject} (f : X ⟶ Y) (g : Y ⟶ X),
      tC X (f ≫ g) = tC Y (g ≫ f) := fun {X Y} f g => by
    change endScalar k (ribbonTrace θ ((f.1 ≫ g.1) ≫ _)) =
      endScalar k (ribbonTrace θ ((g.1 ≫ f.1) ≫ _))
    rw [Category.assoc, CrossingObject.weightSq_naturality Y g, ← Category.assoc f.1,
      TensorCat.ribbonTrace_comm, Category.assoc]
  have htA : ∀ {X Y : D.CrossingObject} (f : X ⟶ Y) (g : Y ⟶ X),
      tA X (f ≫ g) = tA Y (g ≫ f) := fun f g =>
    congrArg (endScalar k) (TensorCat.ribbonTrace_comm (orbifoldTwist D) f g)
  have hAC : ∀ (X : D.CrossingObject) (f : X ⟶ X), tC X f = t * tA X f := fun X f => by
    change endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq)) = _
    rw [← smul_ribbonTrace_psi_eq hD f, endScalar_smul TensorCat.IsFusion.unit_end, mul_comm]
  have key := sum_prod_dim_smul_slotTrace_eq hC.1 hD P φ hφ (Braid.strandPerm w).symm
    (slotsFunctor n) R hR (fun Z g s a b => slotsMap_update_add g s a b)
    (fun Z g s x a => slotsMap_update_smul g s x a) tC htC
    (fun X a b => by
      simp only [tC]
      rw [← endScalar_add TensorCat.IsFusion.unit_end, ← TensorCat.ribbonTrace_add]
      exact congrArg (fun z => endScalar k (ribbonTrace θ z)) (Preadditive.add_comp ..))
    (fun X x a => by
      simp only [tC, smul_eq_mul]
      rw [← endScalar_smul TensorCat.IsFusion.unit_end, ← TensorCat.ribbonTrace_smul]
      exact congrArg (fun z => endScalar k (ribbonTrace θ z)) (Linear.smul_comp ..))
    comp base hπ hbase hcycle
  simp only [smul_eq_mul] at key
  have hdual := sum_slotTrace_rightDual (k := k) (isRibbon_orbifoldTwist D hD)
    (Braid.strandPerm w).symm (slotsFunctor n) R hR tA htA comp base hπ
  refine Eq.trans ?_ (congrArg (t ^ (m + 1) * ·) (Finset.sum_congr rfl fun x _ =>
    congrArg (_ * ·) (slotTrace_id _ _ R tA _ base hπ fun j => ((x j).outᘁ : D.CrossingObject))))
  rw [key, hdual, pow_succ, mul_assoc]
  refine congrArg (t ^ m * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [slotTrace_id, slotTrace_id, hAC, mul_left_comm]

/-- **The surgery sum of `C_A` is that of `C` on pipes**: for an operator `H` natural in the
objects at the slots, with the dual colours of a figure at the seam on the left, and on the right
the pipes with the beads of the weight, traced in `C` with the weight. -/
theorem surgerySum_eq_pipeSum (hC : IsModular k θ) (hD : D.IsSimple) {r : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D.CrossingObject)]
    (P : SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ P a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ P a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (comp : Fin n → Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, comp ((Braid.strandPerm w).symm s) = comp s) (hbase : ∀ j, comp (base j) = j)
    (hcycle : ∀ s, Equiv.Perm.SameCycle (Braid.strandPerm w).symm (base (comp s)) s)
    (H : ∀ W : Fin n → D.CrossingObject, slotsObj W ⟶ slotsObj W)
    (hH : ∀ {W W' : Fin n → D.CrossingObject} (g : ∀ s, W s ⟶ W' s),
      H W ≫ slotsMap g = slotsMap g ≫ H W') (σ : ℤ) :
    surgeryFactor k (orbifoldTwist D) (D.sqrtDim r) σ m *
        ∑ x : Fin m → SimpleClass D.CrossingObject,
          (∏ j, ribbonScalarDim k (orbifoldTwist D) (x j).out) *
            endScalar k (ribbonTrace (orbifoldTwist D)
              (eqToHom (congrArg slotsObj (funext fun s =>
                  congrArg (fun j => ((x j).outᘁ : D.CrossingObject)) (hπ s).symm)) ≫
                slotBraid w (fun s => ((x (comp s)).outᘁ : D.CrossingObject)) ≫
                H fun s => ((x (comp s)).outᘁ : D.CrossingObject))) =
      ((D.phi ^ 4 : kˣ) : k) ^ (m + 1) * (surgeryFactor k θ r σ m *
        ∑ col : Fin m → SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
          slotTrace (Braid.strandPerm w).symm (slotsFunctor (C := D.CrossingObject) n)
            (fun W => slotBraid w W ≫ H W)
            (fun X f => endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq))) comp base hπ
            fun j => ⟨P (col j), weightEndo (φ (col j))⟩) := by
  have hc : ((D.phi ^ 4 : kˣ) : k) *
      endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) hD.endScalar_psi_ne_zero
  have hgne : gaussSum k θ (-1) ≠ 0 := fun h => by
    have := hC.gaussSum_mul_gaussSum k
    rw [h, mul_zero] at this
    classical
    exact (hC.isUnit_premodularDim k).ne_zero this.symm
  rw [sqrtDim, surgeryFactor_div hc hgne hg σ m, mul_pow,
    sum_slotTrace_weightEndo hC hD P φ hφ w comp base hπ hbase hcycle H hH]
  ring

end FieldTheoryResults.Orbifold

end
