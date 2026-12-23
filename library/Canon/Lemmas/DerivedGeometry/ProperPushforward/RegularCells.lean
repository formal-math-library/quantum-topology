import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.CoordinateCells

/-!
# Cells bounding a regular sequence of classes

For cycles of degree zero of an algebra with discrete homology whose classes form a regular
sequence, the algebra with one cell of degree one bounding each of them has for homology the
quotient of `H₀` by their classes.

* `CommDGAlgCat.IsHomologyQuotient.oneCell`: the step by one cell.
* `DerivedGeometry.isHomologyQuotient_coordinateCells`: all the cells.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B B' : CommDGAlgCat.{u} k}

/-- An injective map reflects degrees. -/
theorem mem_deg_of_map_mem_deg (g : B ⟶ B') (hg : Function.Injective g.hom.toAlgHom)
    {w : B.obj.carrier} {n : ℤ} (h : g.hom.toAlgHom w ∈ B'.obj.deg n) : w ∈ B.obj.deg n := by
  classical
  have e := hg ((map_decompose g w n).trans (decompose_of_mem_same _ h))
  exact e ▸ SetLike.coe_mem _

/-- A bijective map reflects cycles. -/
theorem map_mem_cycles_iff (g : B ⟶ B') (hg : Function.Bijective g.hom.toAlgHom)
    {w : B.obj.carrier} {n : ℤ} :
    g.hom.toAlgHom w ∈ homogeneousCycles B' n ↔ w ∈ homogeneousCycles B n := by
  refine ⟨fun h => ⟨mem_deg_of_map_mem_deg g hg.1 h.1, hg.1 ?_⟩, map_mem_cycles g⟩
  rw [g.hom.map_d, map_zero]
  exact h.2

/-- A bijective map reflects boundaries. -/
theorem map_mem_boundaries_iff (g : B ⟶ B') (hg : Function.Bijective g.hom.toAlgHom)
    {w : B.obj.carrier} {n : ℤ} :
    g.hom.toAlgHom w ∈ homogeneousBoundaries B' n ↔ w ∈ homogeneousBoundaries B n := by
  refine ⟨fun ⟨v, hv, e⟩ => ?_, map_mem_boundaries g⟩
  obtain ⟨v, rfl⟩ := hg.2 v
  exact ⟨v, mem_deg_of_map_mem_deg g hg.1 hv, hg.1 ((g.hom.map_d v).trans e)⟩

/-- Homology quotients do not see a bijective map of the target. -/
theorem isHomologyQuotient_comp_iff {f : A ⟶ B} {I : Ideal (zeroCycles A)} (g : B ⟶ B')
    (hg : Function.Bijective g.hom.toAlgHom) :
    IsHomologyQuotient (f ≫ g) I ↔ IsHomologyQuotient f I := by
  have hfg : ∀ z, (f ≫ g).hom.toAlgHom z = g.hom.toAlgHom (f.hom.toAlgHom z) := fun _ => rfl
  refine ⟨fun h => ⟨fun q x hx => ?_, fun q z hz => ?_⟩,
    fun h => ⟨fun q x hx => ?_, fun q z hz => ?_⟩⟩
  · obtain ⟨z, hz, hb⟩ := h.surjective q _ ((map_mem_cycles_iff g hg).2 hx)
    exact ⟨z, hz, (map_mem_boundaries_iff g hg).1 (by rwa [map_sub, ← hfg])⟩
  · rw [← h.mem_boundaries_iff q z hz, hfg, map_mem_boundaries_iff g hg]
  · obtain ⟨x, rfl⟩ := hg.2 x
    obtain ⟨z, hz, hb⟩ := h.surjective q x ((map_mem_cycles_iff g hg).1 hx)
    exact ⟨z, hz, by rw [hfg, ← map_sub]; exact map_mem_boundaries g hb⟩
  · rw [← h.mem_boundaries_iff q z hz, hfg, map_mem_boundaries_iff g hg]

/-- A bijective map is bijective on homology. -/
theorem bijective_homologyModuleMap_of_bijective_toAlgHom (g : B ⟶ B')
    (hg : Function.Bijective g.hom.toAlgHom) (n : ℤ) :
    Function.Bijective (homologyModuleMap g n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective n c
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at hc
    exact (toHomologyModule_eq_zero_iff _).2 ((map_mem_boundaries_iff g hg).1 hc)
  · obtain ⟨⟨z, hz⟩, rfl⟩ := toHomologyModule_surjective n c
    obtain ⟨z, rfl⟩ := hg.2 z
    exact ⟨toHomologyModule B n ⟨z, (map_mem_cycles_iff g hg).1 hz⟩, rfl⟩

/-- Isomorphisms are bijective on elements. -/
theorem bijective_toAlgHom (e : B ≅ B') : Function.Bijective e.hom.hom.toAlgHom :=
  Function.bijective_iff_has_inverse.2 ⟨e.inv.hom.toAlgHom,
    fun x => congrArg (fun g : B ⟶ B => g.hom.toAlgHom x) e.hom_inv_id,
    fun x => congrArg (fun g : B' ⟶ B' => g.hom.toAlgHom x) e.inv_hom_id⟩

variable [Algebra ℚ k]

/-- Attaching one cell along an element that is injective on the homology modulo the ideal. -/
theorem IsHomologyQuotient.oneCell {f : A ⟶ B} {I : Ideal (zeroCycles A)}
    (hf : IsHomologyQuotient f I) (F : zeroCycles A)
    (hF : ∀ q, ∀ z ∈ homogeneousCycles A q,
      z * F.1 ∈ relationCycles A I q → z ∈ relationCycles A I q) :
    IsHomologyQuotient
      (f ≫ (DerivedGeometry.oneCell (zeroCyclesMap f F).2.1 (zeroCyclesMap f F).2.2).incl)
      (I ⊔ Ideal.span {F}) := by
  set c := zeroCyclesMap f F with hc
  have hy : ∀ _ : PUnit.{u + 1}, (⟨0, 1⟩ : OddExtension B) ∈
      (CommDGAlgCat.adjoinOdd c).obj.deg ((1 : ℕ) : ℤ) :=
    fun _ => OddExtension.mem_deg.2
      ⟨zero_mem _, by simpa using SetLike.one_mem_graded B.obj.deg⟩
  have hd : ∀ _ : PUnit.{u + 1}, (CommDGAlgCat.adjoinOdd c).obj.d (⟨0, 1⟩ : OddExtension B) =
      (toAdjoinOdd c).hom.toAlgHom c.1 := fun _ =>
    OddExtension.ext (show B.obj.d 0 + degreeSign B 1 * c.1 = c.1 by
        rw [map_zero, zero_add, degreeSign_one, one_mul])
      (show B.obj.d 1 = 0 from DGAlgCat.d_unit _)
  let G : (DerivedGeometry.oneCell c.2.1 c.2.2).total ⟶ CommDGAlgCat.adjoinOdd c :=
    CellExtension.liftCycles _ _ _ _ (toAdjoinOdd c) (y := fun _ => (⟨0, 1⟩ : OddExtension B)) hy hd
  have hG : (DerivedGeometry.oneCell c.2.1 c.2.2).incl ≫ G = toAdjoinOdd c :=
    CellExtension.incl_liftCycles _ _ _ _ (toAdjoinOdd c) (y := fun _ => (⟨0, 1⟩ : OddExtension B))
      hy hd
  have hGgen : G.hom.toAlgHom (oneCellGen c.2.1 c.2.2) = (⟨0, 1⟩ : OddExtension B) :=
    CellExtension.liftCycles_gen _ _ _ _ (toAdjoinOdd c) (y := fun _ => (⟨0, 1⟩ : OddExtension B))
      hy hd PUnit.unit
  have hodd := oneCell_isOddCell c.2.1 c.2.2
  have hval : ∀ a b : B.obj.carrier, G.hom.toAlgHom
      ((DerivedGeometry.oneCell c.2.1 c.2.2).incl.hom.toAlgHom a +
        oneCellGen c.2.1 c.2.2 * (DerivedGeometry.oneCell c.2.1 c.2.2).incl.hom.toAlgHom b) =
      (⟨a, degreeSign B b⟩ : OddExtension B) := fun a b => by
    have h : ∀ a : B.obj.carrier, G.hom.toAlgHom
        ((DerivedGeometry.oneCell c.2.1 c.2.2).incl.hom.toAlgHom a) =
          (⟨a, 0⟩ : OddExtension B) :=
      fun a => congrArg (fun g : B ⟶ CommDGAlgCat.adjoinOdd c => g.hom.toAlgHom a) hG
    rw [map_add, map_mul, h, h, hGgen]
    exact OddExtension.ext (show a + 0 * b = a by rw [zero_mul, add_zero])
      (show 0 + (0 * 0 + 1 * degreeSign B b) = degreeSign B b by simp)
  have hbij : Function.Bijective G.hom.toAlgHom := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · obtain ⟨⟨a, b⟩, rfl⟩ := hodd.bijective.2 p
      obtain ⟨⟨a', b'⟩, rfl⟩ := hodd.bijective.2 q
      dsimp only at h ⊢
      have e := (hval a b).symm.trans (h.trans (hval a' b'))
      have ha : a = a' := congrArg OddExtension.fst e
      have hb : degreeSign B b = degreeSign B b' := congrArg OddExtension.snd e
      rw [ha, ← degreeSign_degreeSign b, hb, degreeSign_degreeSign]
    · obtain ⟨a, b⟩ : OddExtension B := x
      exact ⟨_, (hval a (degreeSign B b)).trans
        (OddExtension.ext rfl (degreeSign_degreeSign b))⟩
  rw [← isHomologyQuotient_comp_iff G hbij, Category.assoc, hG]
  exact hf.adjoinOdd F hF

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- A class lies in the ideal of some classes when a representative lies in the ideal of
representatives and boundaries. -/
theorem toZeroHomology_mem_span_iff (s : Set (zeroCycles A)) (z : zeroCycles A) :
    toZeroHomology A z ∈ Ideal.span (toZeroHomology A '' s) ↔
      z ∈ Ideal.span s ⊔ zeroBoundaries A := by
  have h : Ideal.comap (Ideal.Quotient.mk (zeroBoundaries A))
      (Ideal.map (Ideal.Quotient.mk (zeroBoundaries A)) (Ideal.span s)) =
      Ideal.span s ⊔ zeroBoundaries A := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
  rw [← h, Ideal.mem_comap, Ideal.map_span]
  rfl

/-- The cycles of degree zero that vanish in homology modulo an ideal. -/
theorem mem_relationCycles_zero_iff (I : Ideal (zeroCycles A)) (z : zeroCycles A) :
    z.1 ∈ relationCycles A I 0 ↔ z ∈ I ⊔ zeroBoundaries A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · suffices h' : z.1 ∈ (((I ⊔ zeroBoundaries A).restrictScalars k).map
        (zeroCycles A).val.toLinearMap) by
      obtain ⟨z', hz', e⟩ := h'
      exact (Subtype.ext e : z' = z) ▸ hz'
    refine relationCycles_le ?_ (fun w hw c hc => ?_) h
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨A.obj.d w, by simpa using A.obj.d_mem hw, A.obj.d_d w⟩,
        Submodule.mem_sup_right ⟨w, by simpa using hw, rfl⟩, rfl⟩
    · exact ⟨⟨w, hw.1, hw.2⟩ * c, Submodule.mem_sup_left (I.mul_mem_left _ hc), rfl⟩
  · obtain ⟨c, hc, b, ⟨w, hw, hdw⟩, rfl⟩ := Submodule.mem_sup.1 h
    refine add_mem ?_ (boundaries_le_relationCycles I 0 ⟨w, by simpa using hw, hdw⟩)
    have := mul_mem_relationCycles (A := A) (q := 0)
      (z := 1) ⟨SetLike.one_mem_graded A.obj.deg, DGAlgCat.d_unit A.obj⟩ hc
    rwa [one_mul] at this

variable [Algebra ℚ k]

/-- **Cells bounding a regular sequence.** For cycles of degree zero of an algebra with discrete
homology, each of whose classes is regular modulo those before it, the cells bounding them compute
the quotient of the homology by them. -/
theorem isHomologyQuotient_coordinateCells
    (hA : ∀ q : ℤ, q ≠ 0 → homogeneousCycles A q ≤ homogeneousBoundaries A q) :
    ∀ {m : ℕ} (t : Fin m → zeroCycles A),
      (∀ (j : Fin m) (x : A.zeroHomology),
        toZeroHomology A (t j) * x ∈
            Ideal.span ((fun l => toZeroHomology A (t l)) '' {l | l < j}) →
          x ∈ Ideal.span ((fun l => toZeroHomology A (t l)) '' {l | l < j})) →
      IsHomologyQuotient (coordinateCells t).incl (Ideal.span (Set.range t))
  | 0, t, _ => by
    rw [Set.range_eq_empty, Ideal.span_empty, ← Category.id_comp (coordinateCells t).incl]
    exact (isHomologyQuotient_comp_iff (coordinateCells t).incl
      (CommDGAlgCat.bijective_toAlgHom (coordinateCellsZero t))).2 isHomologyQuotient_id
  | m + 1, t, hreg => by
    have himage : ∀ j : Fin m, (fun l => toZeroHomology A (Fin.init t l)) '' {l | l < j} =
        (fun l => toZeroHomology A (t l)) '' {l | l < j.castSucc} := fun j => by
      ext x
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, Fin.castSucc_lt_castSucc_iff.2 hl, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hl.trans j.castSucc_lt_last))
        exact ⟨l, Fin.castSucc_lt_castSucc_iff.1 hl, rfl⟩
    have hlast : toZeroHomology A '' Set.range (Fin.init t) =
        (fun l => toZeroHomology A (t l)) '' {l | l < Fin.last m} := by
      ext x
      constructor
      · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
        exact ⟨l.castSucc, l.castSucc_lt_last, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt hl)
        exact ⟨_, ⟨l, rfl⟩, rfl⟩
    have hm := isHomologyQuotient_coordinateCells hA (Fin.init t) fun j x => by
      rw [himage]
      exact hreg j.castSucc x
    have hnext := hm.oneCell (t (Fin.last m)) fun q z hz h => by
      by_cases hq : q = 0
      · subst hq
        let z₀ : zeroCycles A := ⟨z, hz.1, hz.2⟩
        have h' := (mem_relationCycles_zero_iff _ (z₀ * t (Fin.last m))).1 h
        refine (mem_relationCycles_zero_iff _ z₀).2 ((toZeroHomology_mem_span_iff _ z₀).1 ?_)
        rw [hlast]
        refine hreg (Fin.last m) _ ?_
        rw [← hlast, ← map_mul, mul_comm, toZeroHomology_mem_span_iff]
        exact h'
      · exact boundaries_le_relationCycles _ q (hA q hq hz)
    have hincl : ((coordinateCells (Fin.init t)).incl ≫ (lastCell t).incl) ≫
        (coordinateCellsSucc t).hom = (coordinateCells t).incl := by
      rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (incl_unstackCells t)).trans (incl_initCellsMap t)
    have hbij := CommDGAlgCat.bijective_toAlgHom (coordinateCellsSucc t)
    have hspan : Ideal.span (Set.range (Fin.init t)) ⊔ Ideal.span {t (Fin.last m)} =
        Ideal.span (Set.range t) := by
      rw [← Ideal.span_union]
      refine congrArg Ideal.span (Set.ext fun x => ?_)
      simp [Fin.exists_fin_succ', Fin.init, eq_comm, or_comm]
    rw [← hincl, ← hspan]
    exact (isHomologyQuotient_comp_iff _ hbij).2 hnext

end DerivedGeometry
