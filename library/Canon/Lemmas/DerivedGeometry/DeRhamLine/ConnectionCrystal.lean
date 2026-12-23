import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionMultilinear
import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointCategory

/-!
# Tuples of connections on the line as a crystal

A tuple of semifree modules over `k[x]` with connections gives at every point `(A, a)` the tuple
of base changes at `a`, and a map of points and a horizontal map of tuples give the base change
of the map followed by the Taylor transport. This is a functor to the operator category of dg
modules, over the algebras of the points and the positions of the tuples: it is strictly lax
symmetric monoidal.

## Main definitions

* `DerivedGeometry.DeRhamLine.connectionCrystal k`: the functor.
* `DerivedGeometry.DeRhamLine.pointsAlgebra k`: the algebras of the points, in degree zero.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [CommRing k]

variable (k) in
/-- The algebras of the points, in degree zero. -/
def pointsAlgebra : LinePoint k ⥤ CommDGAlgCat.{u} k where
  obj z := CommDGAlgCat.ofAlgebra k z.alg
  map f := ObjectProperty.homMk (DGModule.degreeZeroHom f.toAlgHom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y Z : ConnectionTuples (lineDerivation k)}

variable (X) in
/-- The tuple of base changes at a point. -/
abbrev crystalObj (z : LinePoint k) : ModuleTuple.{u} k :=
  ⟨CommDGAlgCat.ofAlgebra k z.alg, X.index, fun a => (fibreAt (X.obj a) z.pt).toDGModule⟩

variable (X) in
/-- The map to the tuple of base changes. -/
def constantsAt (z : LinePoint k) : X.toSemifree.toModuleTuple ⟶ crystalObj X z where
  algHom := ObjectProperty.homMk (coordHom z.pt)
  indexHom := 𝟙 X.index
  maps a := MultilinearMap.ofSemilinear (coordHom z.pt) X.toSemifree.toModuleTuple.obj a
    (ModuleTuple.fibre_id a) ((crystalObj X z).obj a)
    ((X.obj a).toSemifree.toBaseChange (coordHom z.pt))
    (fun h => (X.obj a).toSemifree.toBaseChange_mem _ h)
    (fun r u => (X.obj a).toSemifree.toBaseChange_smul _ r u)
    (fun u => (X.obj a).toSemifree.toBaseChange_d _ u)

/-- A map out of the base changes, after the map to them. -/
theorem constantsAt_comp_maps {z : LinePoint k} {T : ModuleTuple.{u} k}
    (g : crystalObj X z ⟶ T) (j : Fin T.index.card) (x : Inputs X.obj) :
    ((constantsAt X z ≫ g).maps j).toFun x = (g.maps j).toFun
      (baseChangeElements (fun a => (X.obj a).toSemifree) (coordHom z.pt) x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps j).toFun _ = _
  rw [show crossing (constantsAt X z).indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  refine (g.maps j).congr' fun a _ => DGModule.Homog.ext ?_ rfl
  change ∑ b ∈ fibre (𝟙 X.index : X.index ⟶ X.index) a, (x b).degree = _
  exact (Finset.sum_congr (ModuleTuple.fibre_id (n := X.index) a) fun _ _ => rfl).trans
    (Finset.sum_singleton (fun b => (x b).degree) a)

/-- Maps out of the base changes are known on the modules. -/
theorem crystal_hom_ext {z : LinePoint k} {T : ModuleTuple.{u} k}
    {g h : crystalObj X z ⟶ T} (h₁ : g.algHom = h.algHom) (h₂ : g.indexHom = h.indexHom)
    (e : constantsAt X z ≫ g = constantsAt X z ≫ h) : g = h := by
  obtain ⟨φ, α, g⟩ := g
  obtain ⟨ψ, β, h⟩ := h
  obtain rfl : φ = ψ := h₁
  obtain rfl : α = β := h₂
  refine ModuleTuple.Hom.ext rfl rfl fun j x => congrArg (fun m => m.toFun x)
    (multilinearMap_baseChange_ext (fun a => (X.obj a).toSemifree) (a := coordHom z.pt)
      (f := g j) (g := h j) fun y => ?_)
  refine (constantsAt_comp_maps ⟨φ, α, g⟩ j y).symm.trans (Eq.trans ?_
    (constantsAt_comp_maps ⟨φ, α, h⟩ j y))
  rw [e]

/-- A horizontal map has a base change at every point. -/
theorem exists_pushTuple (F : X ⟶ Y) (z : LinePoint k) :
    ∃ G : crystalObj X z ⟶ crystalObj Y z, G.algHom = 𝟙 _ ∧ G.indexHom = F.1.1.indexHom ∧
      constantsAt X z ≫ G = F.1.1 ≫ constantsAt Y z := by
  have hsq : coordHom z.pt ≫ 𝟙 _ = F.1.1.algHom.hom ≫ coordHom z.pt :=
    (Category.comp_id _).trans ((Category.id_comp (coordHom z.pt)).symm.trans
      (congrArg (· ≫ coordHom z.pt) (congrArg InducedCategory.Hom.hom F.1.2).symm))
  choose g hg using fun j => exists_baseChangeMultilinearMap
    (φ' := 𝟙 (CommDGAlgCat.ofAlgebra k z.alg).obj) (fun a => (X.obj a).toSemifree) hsq
    (F.1.1.maps j)
  let G : crystalObj X z ⟶ crystalObj Y z := ⟨𝟙 _, F.1.1.indexHom, g⟩
  refine ⟨G, rfl, rfl, ModuleTuple.Hom.ext ?_ ?_ fun j x => ?_⟩
  · exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (fun q : (polynomialDGAlgebra k 1).1 ⟶ (polynomialDGAlgebra k 1).1 =>
        q ≫ (constantsAt Y z).algHom) F.1.2.symm))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine (constantsAt_comp_maps G j x).trans ?_
  refine (hg j x).trans ?_
  change _ = ((crossing F.1.1.indexHom _ _).negOnePow : ℤ) •
    (Y.obj j).toSemifree.toBaseChange (coordHom z.pt) ((F.1.1.maps j).toFun x)
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · rfl
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ e, e ∈ fibre (F.1.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
      F.1.1.indexHom e = some j := fun e he => by
    have he' : (F.1.1.indexHom e).bind some = some j := mem_fibre.1 he
    rwa [Option.bind_fun_some] at he'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- The base change of a horizontal map at a point. -/
def pushTuple (F : X ⟶ Y) (z : LinePoint k) : crystalObj X z ⟶ crystalObj Y z :=
  (exists_pushTuple F z).choose

theorem pushTuple_algHom (F : X ⟶ Y) (z : LinePoint k) : (pushTuple F z).algHom = 𝟙 _ :=
  (exists_pushTuple F z).choose_spec.1

theorem pushTuple_indexHom (F : X ⟶ Y) (z : LinePoint k) :
    (pushTuple F z).indexHom = F.1.1.indexHom :=
  (exists_pushTuple F z).choose_spec.2.1

/-- The base change extends the map. -/
theorem constantsAt_pushTuple (F : X ⟶ Y) (z : LinePoint k) :
    constantsAt X z ≫ pushTuple F z = F.1.1 ≫ constantsAt Y z :=
  (exists_pushTuple F z).choose_spec.2.2

theorem pushTuple_id (z : LinePoint k) : pushTuple (𝟙 X) z = 𝟙 (crystalObj X z) :=
  crystal_hom_ext (pushTuple_algHom _ z) (pushTuple_indexHom _ z)
    ((constantsAt_pushTuple _ z).trans ((Category.id_comp _).trans (Category.comp_id _).symm))

theorem pushTuple_comp (F : X ⟶ Y) (G : Y ⟶ Z) (z : LinePoint k) :
    pushTuple (F ≫ G) z = pushTuple F z ≫ pushTuple G z := by
  refine crystal_hom_ext ?_ ?_ ?_
  · show _ = (pushTuple F z).algHom ≫ (pushTuple G z).algHom
    rw [pushTuple_algHom, pushTuple_algHom, pushTuple_algHom]
    exact (Category.id_comp _).symm
  · show _ = (pushTuple F z).indexHom ≫ (pushTuple G z).indexHom
    rw [pushTuple_indexHom, pushTuple_indexHom, pushTuple_indexHom]
    rfl
  · rw [constantsAt_pushTuple, ← Category.assoc, constantsAt_pushTuple, Category.assoc,
      constantsAt_pushTuple, ← Category.assoc]
    rfl

variable {z w v : LinePoint k}

/-- The displacement of a map of points. -/
abbrev displacement (f : z ⟶ w) : w.alg :=
  f.toAlgHom z.pt - w.pt

theorem isNilpotent_displacement (f : z ⟶ w) : IsNilpotent (displacement f) := by
  have h := f.isNilpotent
  rwa [LinePoint.coord_alg, LinePoint.coord_alg] at h

theorem apply_pt (f : z ⟶ w) : f.toAlgHom z.pt = w.pt + displacement f :=
  (add_sub_cancel _ _).symm

variable [Algebra ℚ k]

variable (X) in
/-- The Taylor transport of the base changes along a map of points. -/
def transportTuple (f : z ⟶ w) : crystalObj X z ⟶ crystalObj X w where
  algHom := (pointsAlgebra k).map f
  indexHom := 𝟙 X.index
  maps a := MultilinearMap.ofSemilinear (DGModule.degreeZeroHom f.toAlgHom) (crystalObj X z).obj a
    (ModuleTuple.fibre_id a) ((crystalObj X w).obj a)
    (pushLin (X.obj a) f.toAlgHom w.pt (displacement f)).toAddMonoidHom
    (fun h => pushLin_mem (X.obj a) (a := z.pt) (isNilpotent_displacement f) h)
    (fun r u => pushLin_smul (X.obj a) r u)
    (fun u => pushLin_d (X.obj a) (isNilpotent_displacement f) (apply_pt f) u)

/-- Transports compose. -/
theorem transportTuple_comp (f : z ⟶ w) (g : w ⟶ v) :
    transportTuple X (f ≫ g) = transportTuple X f ≫ transportTuple X g := by
  refine ModuleTuple.Hom.ext ((pointsAlgebra k).map_comp f g) (Category.id_comp _).symm
    fun j x => ?_
  change pushLin (X.obj j) (g.toAlgHom.comp f.toAlgHom) v.pt (displacement (f ≫ g)) (x j).val =
    ((crossing _ _ _).negOnePow : ℤ) • pushLin (X.obj j) g.toAlgHom v.pt (displacement g)
      (pushLin (X.obj j) f.toAlgHom w.pt (displacement f) (x j).val)
  rw [show crossing (transportTuple X f).indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  have he : displacement (f ≫ g) = displacement g + g.toAlgHom (displacement f) := by
    simp [displacement]
  suffices h : ∀ u : (X.obj j).toSemifree.basis →₀ z.alg,
      pushLin (X.obj j) (g.toAlgHom.comp f.toAlgHom) v.pt (displacement (f ≫ g)) u =
        pushLin (X.obj j) g.toAlgHom v.pt (displacement g)
          (pushLin (X.obj j) f.toAlgHom w.pt (displacement f) u) from h (x j).val
  intro u
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c =>
    rw [pushLin_single, pushLin_single, pushLin_smul, pushLin_transportGen (X.obj j)
      (isNilpotent_displacement f) (isNilpotent_displacement g) (apply_pt g), he]
    all_goals rfl

theorem transportTuple_id : transportTuple X (𝟙 z) = 𝟙 (crystalObj X z) := by
  refine ModuleTuple.Hom.ext rfl rfl fun j x => ?_
  change pushLin (X.obj j) (AlgHom.id k z.alg) z.pt (displacement (𝟙 z)) (x j).val = (x j).val
  rw [show displacement (𝟙 z) = 0 by simp [displacement]]
  suffices h : ∀ u : (X.obj j).toSemifree.basis →₀ z.alg,
      pushLin (X.obj j) (AlgHom.id k z.alg) z.pt 0 u = u from h (x j).val
  intro u
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c =>
    rw [pushLin_single, transportGen_zero, evalLin, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, AlgHom.toLinearMap_apply, map_one, Finsupp.smul_single,
      smul_eq_mul, mul_one, AlgHom.id_apply]

/-- **Transport commutes with horizontal maps.** -/
theorem pushTuple_transportTuple (F : X ⟶ Y) (f : z ⟶ w) :
    pushTuple F z ≫ transportTuple Y f = transportTuple X f ≫ pushTuple F w := by
  refine crystal_hom_ext ?_ ?_ ?_
  · exact (congrArg (· ≫ _) (pushTuple_algHom F z)).trans ((Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (pushTuple_algHom F w)).symm))
  · exact (congrArg (· ≫ 𝟙 Y.index) (pushTuple_indexHom F z)).trans ((Category.comp_id _).trans
      ((Category.id_comp _).symm.trans (congrArg (𝟙 X.index ≫ ·) (pushTuple_indexHom F w)).symm))
  rw [← Category.assoc, constantsAt_pushTuple, Category.assoc]
  have hF := constantsAt_pushTuple F w
  revert hF
  have hα := pushTuple_indexHom F w
  have hφ := pushTuple_algHom F w
  revert hα hφ
  generalize pushTuple F w = P
  obtain ⟨φ, α, G⟩ := P
  rintro rfl rfl hF
  have hG : ∀ j x, (G j).toFun
      (baseChangeElements (fun a => (X.obj a).toSemifree) (coordHom w.pt) x) =
      evalLin (Y.obj j) w.pt ((F.1.1.maps j).toFun x) := fun j x => by
    refine (constantsAt_comp_maps ⟨_, _, G⟩ j x).symm.trans ?_
    rw [hF]
    change ((crossing F.1.1.indexHom _ _).negOnePow : ℤ) •
      (Y.obj j).toSemifree.toBaseChange (coordHom w.pt) ((F.1.1.maps j).toFun x) = _
    rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    · exact (evalLin_eq (Y.obj j) w.pt _).symm
    rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
    have key : ∀ e, e ∈ fibre (F.1.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
        F.1.1.indexHom e = some j := fun e he => by
      have he' : (F.1.1.indexHom e).bind some = some j := mem_fibre.1 he
      rwa [Option.bind_fun_some] at he'
    obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
    obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
    exact lt_irrefl _ h
  refine ModuleTuple.Hom.ext ?_ ?_ fun j x => ?_
  · refine ((congrArg (· ≫ _) F.1.2).trans ?_)
    refine (Category.id_comp _).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    rfl
  · exact (congrArg (F.1.1.indexHom ≫ ·) (Category.comp_id _)).trans ((Category.comp_id _).trans
      (((congrArg (𝟙 X.index ≫ ·) (Category.id_comp _)).trans (Category.id_comp _)).symm))
  refine Eq.trans ?_ (constantsAt_comp_maps (transportTuple X f ≫ ⟨_, _, G⟩) j x).symm
  change ((crossing F.1.1.indexHom _ _).negOnePow : ℤ) •
      (((crossing (𝟙 Y.index : Y.index ⟶ Y.index) _ _).negOnePow : ℤ) •
        pushLin (Y.obj j) f.toAlgHom w.pt (displacement f)
          ((Y.obj j).toSemifree.toBaseChange (coordHom z.pt) ((F.1.1.maps j).toFun x))) =
    ((crossing (𝟙 X.index : X.index ⟶ X.index) _ _).negOnePow : ℤ) • (G j).toFun _
  have h₁ : ∀ (d : Fin X.index.card → ℤ),
      crossing F.1.1.indexHom
        (fibre (F.1.1.indexHom ≫ 𝟙 Y.index ≫ 𝟙 Y.index : X.index ⟶ Y.index) j) d = 0 := fun d =>
    crossing_eq_zero d fun a ha b hb ⟨_, i, i', hi, hi', h⟩ => by
      have key : ∀ c, c ∈ fibre (F.1.1.indexHom ≫ 𝟙 Y.index ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
          F.1.1.indexHom c = some j := fun c hc => by
        have hc' : (F.1.1.indexHom c).bind (fun l => (some l).bind some) = some j :=
          mem_fibre.1 hc
        revert hc'
        cases F.1.1.indexHom c <;> simp
      obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
      obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
      exact lt_irrefl _ h
  have sign : ∀ {m : ℤ} {V : Type u} [AddCommGroup V] (v : V),
      m = 0 → (m.negOnePow : ℤ) • v = v := fun v h => by
    rw [h, Int.negOnePow_zero, Units.val_one, one_smul]
  refine ((sign _ (h₁ _)).trans (sign _ (Koszul.crossing_id_eq_zero _ _))).trans
    (Eq.trans ?_ (sign _ (Koszul.crossing_id_eq_zero _ _)).symm)
  refine ((congrArg _ (evalLin_eq (Y.obj j) z.pt _).symm).trans
    (pushLin_evalLin (Y.obj j) (isNilpotent_displacement f) (apply_pt f) _)).trans
      ((transportGen_multilinear (isNilpotent_displacement f)
        (fun y => (F.1.1.maps j).toFun y) (fun y => F.2 j y) (G j) (hG j) x).trans ?_)
  refine (G j).congr' fun a ha => ?_
  refine (if_pos ha).trans ?_
  refine DGModule.Homog.ext ?_ ?_
  · change (x a).degree = ∑ b ∈ fibre (𝟙 X.index : X.index ⟶ X.index) a, (x b).degree
    rw [ModuleTuple.fibre_id, Finset.sum_singleton]
  · change _ = pushLin (X.obj a) f.toAlgHom w.pt (displacement f)
      ((X.obj a).toSemifree.toBaseChange (coordHom z.pt) (x a).val)
    exact ((congrArg _ (evalLin_eq (X.obj a) z.pt _).symm).trans
      (pushLin_evalLin (X.obj a) (isNilpotent_displacement f) (apply_pt f) _)).symm

variable (k) in
/-- **The crystal of tuples of connections on the line.** -/
def connectionCrystal :
    LinePoint k × ConnectionTuples (lineDerivation k) ⥤ ModuleTuple.{u} k where
  obj p := crystalObj p.2 p.1
  map {p q} g := pushTuple g.2 p.1 ≫ transportTuple q.2 g.1
  map_id p := by
    change pushTuple (𝟙 p.2) p.1 ≫ transportTuple p.2 (𝟙 p.1) = _
    rw [pushTuple_id, transportTuple_id, Category.id_comp]
  map_comp {p q r} g h := by
    change pushTuple (g.2 ≫ h.2) p.1 ≫ transportTuple r.2 (g.1 ≫ h.1) = _
    rw [pushTuple_comp, transportTuple_comp, Category.assoc, Category.assoc,
      ← Category.assoc (pushTuple h.2 p.1), pushTuple_transportTuple h.2 g.1, Category.assoc]

/-- The crystal keeps the positions. -/
theorem connectionCrystal_map_indexHom {p q : LinePoint k × ConnectionTuples (lineDerivation k)}
    (g : p ⟶ q) : ((connectionCrystal k).map g).indexHom = g.2.1.1.indexHom :=
  (congrArg (· ≫ 𝟙 q.2.index) (pushTuple_indexHom g.2 p.1)).trans (Category.comp_id _)

end DerivedGeometry.DeRhamLine

end
