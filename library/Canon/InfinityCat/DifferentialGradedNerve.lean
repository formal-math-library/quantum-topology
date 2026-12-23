import Canon.InfinityCat.DifferentialGradedNerve.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The differential graded nerve and the two ordinary nerves next to it

The simplices of the differential graded nerve of `C` that vanish on every chain with an interior
entry form a simplicial subset isomorphic to the nerve of the category of cycles of degree `0`.
The differential graded nerve maps to the nerve of the homotopy category of `C`, and this map
induces an isomorphism of homotopy categories.

## Main definitions

* `InfinityCat.strictSimplices`: the simplicial subset.
* `InfinityCat.nerveToDGNerve`: the map to the differential graded nerve from the nerve of the
  category of cycles of degree `0`.
* `InfinityCat.dgNerveToHomotopyCategory`: the map from it to the nerve of the homotopy category.
-/

universe w v u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

open DGNerve EnrichedDGCategory

namespace DGNerve.Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {n : ℕ}

/-- The morphism of the category of cycles of degree `0` on the edge `i ≤ j` of a simplex. -/
def edgeCycle (x : Simplex k C n) (i j : Fin (n + 1)) (h : i ≤ j) :
    ZeroCycles.mk (k := k) (x.obj i) ⟶ .mk (x.obj j) :=
  ⟨x.f 0 i j Fin.elim0 ⟨h, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩,
    LinearMap.mem_ker.2 (x.d_f_zero' i j _ _)⟩

/-- The value on a chain without interior entries depends on its two ends alone. -/
theorem f_zero_congr (x : Simplex k C n) (i j : Fin (n + 1)) (c c' : Fin 0 → Fin (n + 1))
    (h : IsChain i j c) (h' : IsChain i j c') : x.f 0 i j c h = x.f 0 i j c' h' := by
  obtain rfl : c = c' := funext fun a => a.elim0
  rfl

/-- The cycle on `i ≤ i` is the identity. -/
theorem edgeCycle_self (x : Simplex k C n) (i : Fin (n + 1)) :
    x.edgeCycle i i le_rfl = 𝟙 (ZeroCycles.mk (x.obj i) : ZeroCycles k C) := by
  apply Subtype.ext
  exact x.f_self i _ _

/-- The differential of the value on `i ≤ j ≤ l` is the composite of the cycles on `i ≤ j` and on
`j ≤ l` less the cycle on `i ≤ l`. -/
theorem d_f_one (x : Simplex k C n) (i j l : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ l)
    (hc : IsChain i l fun _ : Fin 1 => j) :
    ((hom (k := k) (x.obj i) (x.obj l)).d 1 0).hom (x.f 1 i l (fun _ => j) hc) =
      (x.edgeCycle i j h ≫ x.edgeCycle j l h').1 - (x.edgeCycle i l (h.trans h')).1 := by
  refine (x.d_f_succ' 0 i l (fun _ => j) hc).trans ?_
  rw [Fin.sum_univ_one, show ((0 + 1 - ((0 : Fin 1) : ℕ) : ℕ) : ℤ) = 1 from rfl,
    Int.negOnePow_one, Units.neg_smul, one_smul, neg_sub]
  exact congrArg₂ (· - ·) (congrArg₂ (fun a b => EnrichedDGCategory.comp (k := k) 0 0 0 rfl a b)
      (x.f_zero_congr j l _ _ _ _) (x.f_zero_congr i j _ _ _ _))
    (x.f_zero_congr i l _ _ _ _)

/-- The cycle on `i ≤ l` is homotopic to the composite of those on `i ≤ j` and on `j ≤ l`. -/
theorem edgeCycle_homotopic (x : Simplex k C n) (i j l : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ l) :
    homotopyRel k C (x.edgeCycle i j h ≫ x.edgeCycle j l h') (x.edgeCycle i l (h.trans h')) :=
  ⟨_, x.d_f_one i j l h h' ⟨h.trans h', fun _ _ _ => le_rfl, fun _ => h, fun _ => h'⟩⟩

/-- If a simplex vanishes on the chains with an interior entry, its cycles compose. -/
theorem edgeCycle_comp (x : Simplex k C n) (hx : ∀ m i j c h, x.f (m + 1) i j c h = 0)
    (i j l : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ l) :
    x.edgeCycle i l (h.trans h') = x.edgeCycle i j h ≫ x.edgeCycle j l h' := by
  have := x.d_f_one i j l h h' ⟨h.trans h', fun _ _ _ => le_rfl, fun _ => h, fun _ => h'⟩
  rw [hx 0 i l] at this
  exact Subtype.ext (sub_eq_zero.1 (this.symm.trans (map_zero _))).symm

/-- A string of composable cycles of degree `0` as a simplex: the value on a chain without interior
entries is the composite between its ends, the other values are zero. -/
def ofComposableArrows (F : ComposableArrows (ZeroCycles k C) n) : Simplex k C n where
  obj i := (F.obj i).as
  f m i j _ h := match m with
    | 0 => (F.map (homOfLE h.le)).1
    | _ + 1 => 0
  f_self i _ h := congrArg Subtype.val (F.map_id i)
  f_eq_zero _ _ _ _ _ _ := rfl
  d_f_zero i j _ h _ := LinearMap.mem_ker.1 (F.map (homOfLE h.le)).2
  d_f_succ m i j c h _ := by
    cases m with
    | zero =>
      rw [Fin.sum_univ_one]
      refine (map_zero _).trans ?_
      refine (congrArg _ (sub_eq_zero.2 ?_)).trans (smul_zero _) |>.symm
      exact (congrArg Subtype.val (congrArg F.map (rfl :
        homOfLE h.le = homOfLE (h.left_le 0) ≫ homOfLE (h.le_right 0)))).trans
          (congrArg Subtype.val (F.map_comp _ _))
    | succ m =>
      refine (map_zero _).trans (Finset.sum_eq_zero fun t _ => ?_).symm
      refine (congrArg _ (sub_eq_zero.2 ?_)).trans (smul_zero _)
      refine Eq.symm ?_
      induction t using Fin.cases with
      | zero => exact LinearMap.congr_fun (map_zero _) _
      | succ u => exact map_zero _

/-- The string of cycles of a simplex that vanishes on the chains with an interior entry. -/
def toComposableArrows (x : Simplex k C n) (hx : ∀ m i j c h, x.f (m + 1) i j c h = 0) :
    ComposableArrows (ZeroCycles k C) n where
  obj i := .mk (x.obj i)
  map {i j} e := x.edgeCycle i j (leOfHom e)
  map_id i := x.edgeCycle_self i
  map_comp {i j l} e e' := x.edgeCycle_comp hx i j l (leOfHom e) (leOfHom e')

theorem ofComposableArrows_toComposableArrows (x : Simplex k C n)
    (hx : ∀ m i j c h, x.f (m + 1) i j c h = 0) :
    ofComposableArrows (x.toComposableArrows hx) = x := by
  refine ext_of_f rfl (heq_of_eq ?_)
  funext m i j c h
  cases m with
  | zero => exact x.f_zero_congr _ _ _ _ _ _
  | succ m => exact (hx m i j c h).symm

theorem toComposableArrows_ofComposableArrows (F : ComposableArrows (ZeroCycles k C) n) :
    (ofComposableArrows F).toComposableArrows (fun _ _ _ _ _ => rfl) = F :=
  rfl

end DGNerve.Simplex

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]

/-- The simplicial subset of the differential graded nerve formed by the simplices that vanish on
every chain with an interior entry. -/
def strictSimplices : (dgNerve k C).Subcomplex where
  obj _ := {x | ∀ m i j c h, Simplex.f x (m + 1) i j c h = 0}
  map _ _ hx m _ _ _ _ := hx m _ _ _ _

/-- The nerve of the category of cycles of degree `0` is isomorphic to this simplicial subset. -/
def nerveIsoStrictSimplices : nerve (ZeroCycles k C) ≅ (strictSimplices k C : SSet.{max u v}) where
  hom :=
    { app Δ := ↾fun F => ⟨Simplex.ofComposableArrows F, fun _ _ _ _ _ => rfl⟩
      naturality Δ Δ' θ := by
        ext F
        refine Subtype.ext (Simplex.ext_of_f rfl (heq_of_eq ?_))
        funext m i j c h
        cases m <;> rfl }
  inv :=
    { app Δ := ↾fun x => Simplex.toComposableArrows x.1 x.2
      naturality Δ Δ' θ := by
        ext x
        refine CategoryTheory.Functor.ext (fun i => rfl) fun i j e => ?_
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        apply Subtype.ext
        exact Simplex.f_zero_congr x.1 _ _ _ _ _ _ }
  hom_inv_id := by
    ext Δ F
    exact Simplex.toComposableArrows_ofComposableArrows F
  inv_hom_id := by
    ext Δ x
    exact Subtype.ext (Simplex.ofComposableArrows_toComposableArrows x.1 x.2)

/-- The map to the differential graded nerve from the nerve of the category of cycles of degree
`0`: an isomorphism onto the simplicial subset of the simplices that vanish on every chain with an
interior entry.

See more: lurie-ha p.82 -/
def nerveToDGNerve : nerve (ZeroCycles k C) ⟶ dgNerve k C :=
  (nerveIsoStrictSimplices k C).hom ≫ (strictSimplices k C).ι

variable {k C}

namespace DGNerve

namespace Simplex

/-- An edge is the simplex of its cycle. -/
theorem eq_ofComposableArrows (x : Simplex k C 1) :
    x = ofComposableArrows (ComposableArrows.mk₁ (x.edgeCycle 0 1 (Fin.zero_le 1))) := by
  refine (x.ofComposableArrows_toComposableArrows fun m i j c h => x.f_eq_zero m i j c h fun hs =>
    (show ∀ a b c : Fin 2, ¬ (a < b ∧ b < c) by decide) i (c 0) j
      ⟨hs.left_lt 0, hs.lt_right 0⟩).symm.trans
        (congrArg ofComposableArrows (ComposableArrows.ext₁ rfl rfl ?_))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A triangle with the homotopy changed by `z` and the long edge by its boundary. -/
def addHomotopy (x : Simplex k C 2) (z : (hom (k := k) (x.obj 0) (x.obj 2)).X 1) :
    Simplex k C 2 where
  obj := x.obj
  f m i j c h := match m, i, j, c, h with
    | 0, 0, 2, c, h => x.f 0 0 2 c h - ((hom (k := k) (x.obj 0) (x.obj 2)).d 1 0).hom z
    | 1, 0, 2, c, h => x.f 1 0 2 c h + if c 0 = 1 then z else 0
    | m, i, j, c, h => x.f m i j c h
  f_self i c h := by
    match i with
    | 0 => exact x.f_self 0 c h
    | 1 => exact x.f_self 1 c h
    | 2 => exact x.f_self 2 c h
  f_eq_zero m i j c h hn := by
    match m, i, j, c, h, hn with
    | 0, 0, 2, c, h, hn =>
      refine (congrArg₂ (· + ·) (x.f_eq_zero 0 0 2 c h hn) (if_neg fun hc => hn ?_)).trans
        (add_zero _)
      obtain rfl : c = fun _ => 1 := funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hc
      exact ⟨by decide, fun s t hst => absurd hst (Fin.subsingleton_one.elim s t).not_lt,
        fun _ => by decide, fun _ => by decide⟩
    | m + 1, i, j, c, h, hn => exact x.f_eq_zero (m + 1) i j c h hn
    | 0, 1, j, c, h, hn => exact x.f_eq_zero 0 1 j c h hn
    | 0, 2, j, c, h, hn => exact x.f_eq_zero 0 2 j c h hn
    | 0, 0, 0, c, h, hn => exact x.f_eq_zero 0 0 0 c h hn
    | 0, 0, 1, c, h, hn => exact x.f_eq_zero 0 0 1 c h hn
  d_f_zero i j c h hs := by
    match i, j, c, h, hs with
    | 0, 2, c, h, hs =>
      refine (map_sub _ _ _).trans ((congrArg₂ (· - ·) (x.d_f_zero 0 2 c h hs) ?_).trans
        (sub_zero _))
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((hom (k := k) (x.obj 0) (x.obj 2)).d_comp_d 1 0 (-1))) z
    | 1, j, c, h, hs => exact x.d_f_zero 1 j c h hs
    | 2, j, c, h, hs => exact x.d_f_zero 2 j c h hs
    | 0, 0, c, h, hs => exact x.d_f_zero 0 0 c h hs
    | 0, 1, c, h, hs => exact x.d_f_zero 0 1 c h hs
  d_f_succ m i j c h hs := by
    have key : ∀ a b c : Fin 3, a < b → b < c → a = 0 ∧ b = 1 ∧ c = 2 := by decide
    obtain ⟨rfl, hc, rfl⟩ := key i (c 0) j (hs.left_lt 0) (hs.lt_right 0)
    obtain rfl : m = 0 := by
      by_contra hm
      exact (hs.strictMono (show (0 : Fin (m + 1)) < Fin.last m from
        Fin.lt_def.2 (Nat.pos_of_ne_zero hm))).ne
          (hc.trans (key 0 (c (Fin.last m)) 2 (hs.left_lt _) (hs.lt_right _)).2.1.symm)
    obtain rfl : c = fun _ => 1 := funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hc
    rw [Fin.sum_univ_one]
    refine (map_add _ _ _).trans ((congrArg₂ (· + ·) ((x.d_f_succ 0 0 2 _ h hs).trans
      (Fin.sum_univ_one _)) (congrArg _ (if_pos rfl))).trans ?_)
    have swap (a b e : (hom (k := k) (x.obj 0) (x.obj 2)).X 0) :
        ((1 : ℕ) : ℤ).negOnePow • (a - b) + e = ((1 : ℕ) : ℤ).negOnePow • (a - e - b) := by
      rw [Nat.cast_one, Int.negOnePow_one, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
      abel
    exact swap _ _ _

end Simplex

open SSet SSet.Truncated.HomotopyCategory

variable (k C) in
/-- The functor from the category of cycles of degree `0` to the homotopy category of the
differential graded nerve. -/
def cycleClass : ZeroCycles k C ⥤ hoFunctor.obj (dgNerve k C) where
  obj X := mk ((nerveToDGNerve k C).app _ (nerveEquiv.symm X))
  map f := homMk ((nerve.edgeMk f).map (nerveToDGNerve k C)).toTruncated
  map_id X := (congrArg (fun e => homMk (e.map (nerveToDGNerve k C)).toTruncated)
    (nerve.edgeMk_id X)).trans ((congrArg (fun e => homMk e.toTruncated)
      (Edge.map_id _ (nerveToDGNerve k C))).trans (homMk_id _))
  map_comp f g := (homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff f g _).2 rfl).some.map (nerveToDGNerve k C)).toTruncated).symm

/-- Homotopic cycles bound a triangle with an identity. -/
theorem nonempty_compStruct {X Y : ZeroCycles k C} {f g : X ⟶ Y} (h : homotopyRel k C f g) :
    Nonempty (Edge.CompStruct ((nerve.edgeMk f).map (nerveToDGNerve k C))
      ((nerve.edgeMk (𝟙 Y)).map (nerveToDGNerve k C))
      ((nerve.edgeMk g).map (nerveToDGNerve k C))) := by
  obtain ⟨z, hz⟩ := h
  have hg : Subtype.val (f ≫ 𝟙 Y) - ((hom (k := k) X.as Y.as).d 1 0).hom z = g.1 := by
    rw [Category.comp_id, hz, sub_sub_cancel]
  exact ⟨.mk ((Simplex.ofComposableArrows (ComposableArrows.mk₂ f (𝟙 Y))).addHomotopy z)
    (Simplex.eq_ofComposableArrows _) (Simplex.eq_ofComposableArrows _)
    ((Simplex.eq_ofComposableArrows _).trans (congrArg
      (fun e : X ⟶ Y => Simplex.ofComposableArrows (ComposableArrows.mk₁ e)) (Subtype.ext hg)))⟩

/-- Homotopic cycles have one class. -/
theorem cycleClass_map_eq {X Y : ZeroCycles k C} {f g : X ⟶ Y} (h : homotopyRel k C f g) :
    (cycleClass k C).map f = (cycleClass k C).map g :=
  ((Category.comp_id _).symm.trans (congrArg _ ((cycleClass k C).map_id Y).symm)).trans
    (homMk_comp_homMk (nonempty_compStruct h).some.toTruncated)

variable (k C) in
/-- The functor to the homotopy category of the differential graded nerve from that of the nerve
of the homotopy category of `C`. -/
def classFunctor :
    hoFunctor.obj (nerve (HomotopyCategory k C)) ⥤ hoFunctor.obj (dgNerve k C) :=
  lift (fun x => nerveEquiv x) (fun e => nerve.homEquiv (Edge.ofTruncated e))
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h)) ⋙
  CategoryTheory.Quotient.lift _ (cycleClass k C) fun _ _ _ _ h => cycleClass_map_eq h

/-- Functors out of the homotopy category of a simplicial set agree if they do on edges. -/
theorem hoFunctor_ext {X : SSet.{u}} {D : Type*} [Category D] {F G : hoFunctor.obj X ⥤ D}
    (h : ∀ {x y : X _⦋0⦌} (e : Edge x y),
      Arrow.mk (F.map (homMk e.toTruncated)) = Arrow.mk (G.map (homMk e.toTruncated))) : F = G :=
  functor_ext (fun x => congrArg Comma.left (h (Edge.id x))) fun _ _ e =>
    ((Arrow.mk_eq_mk_iff _ _).1 (h (Edge.ofTruncated e))).choose_spec.choose_spec

/-- A map to the nerve of the homotopy category of `C` that sends every edge to the class of its
cycle induces an isomorphism of homotopy categories. -/
theorem isIso_hoFunctor_map {F : dgNerve k C ⟶ nerve (HomotopyCategory k C)}
    (hF : ∀ a : (dgNerve k C) _⦋1⦌, F.app _ a = ComposableArrows.mk₁
      ((CategoryTheory.Quotient.functor (homotopyRel k C)).map
        (Simplex.edgeCycle a 0 1 (Fin.zero_le 1)))) :
    IsIso (hoFunctor.map F) := by
  have key {x y} (e : (nerve (HomotopyCategory k C)).Edge x y) (a : (dgNerve k C) _⦋1⦌)
      (h : F.app _ a = e.edge) : Arrow.mk ((classFunctor k C).map (homMk e.toTruncated)) =
        Arrow.mk (homMk (Edge.mk' a).toTruncated) := by
    let c := Simplex.edgeCycle a 0 1 (Fin.zero_le 1)
    let Q := CategoryTheory.Quotient.lift _ (cycleClass k C) fun _ _ _ _ h => cycleClass_map_eq h
    have h' : Arrow.mk (nerve.homEquiv e) = Arrow.mk ((CategoryTheory.Quotient.functor _).map c) :=
      ComposableArrows.arrowEquiv.symm.injective ((congrArg Edge.edge
        (nerve.homEquiv.symm_apply_apply e)).trans (h.symm.trans (hF a)))
    exact (congrArg (fun f => Arrow.mk (Q.map f)) (Category.id_comp _)).trans
      ((congrArg Q.mapArrow.obj h').trans (congr_arrowMk_homMk
        ((nerve.edgeMk c).map (nerveToDGNerve k C)).toTruncated (Edge.mk' a).toTruncated
          (Simplex.eq_ofComposableArrows a).symm))
  refine ⟨(classFunctor k C).toCatHom, ?_, ?_⟩ <;> ext1 <;> refine hoFunctor_ext fun {x y} e => ?_
  · exact (key (e.map F) e.edge rfl).trans (congr_arrowMk_homMk _ e.toTruncated rfl)
  · obtain ⟨c, hc⟩ := (CategoryTheory.Quotient.functor (homotopyRel k C)).map_surjective
      (X := (nerveEquiv x).as) (Y := (nerveEquiv y).as) (nerve.homEquiv e)
    have ha : F.app _ ((nerveToDGNerve k C).app (op ⦋1⦌) (ComposableArrows.mk₁ c)) = e.edge :=
      (hF _).trans ((congrArg ComposableArrows.mk₁ hc).trans
        (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply e)))
    exact (congrArg (hoFunctor.map F).toFunctor.mapArrow.obj (key e _ ha)).trans
      (congr_arrowMk_homMk _ e.toTruncated ha)

end DGNerve

variable (k C)

/-- The map from the differential graded nerve of `C` to the nerve of its homotopy category that
sends an edge `i ≤ j` of a simplex to the homotopy class of its cycle; it induces an isomorphism of
homotopy categories. -/
def hoDGNerve : {F : dgNerve k C ⟶ nerve (HomotopyCategory k C) // IsIso (SSet.hoFunctor.map F)} :=
  ⟨{ app Δ := ↾fun (x : DGNerve.Simplex k C Δ.unop.len) =>
      { obj := fun i => ⟨ZeroCycles.mk (x.obj i)⟩
        map := fun {i j} e =>
          (CategoryTheory.Quotient.functor (homotopyRel k C)).map (x.edgeCycle i j (leOfHom e))
        map_id := fun i => (congrArg (CategoryTheory.Quotient.functor _).map
          (x.edgeCycle_self i)).trans (CategoryTheory.Functor.map_id _ _)
        map_comp := fun {i j l} e e' =>
          ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (CategoryTheory.Quotient.sound _
            (x.edgeCycle_homotopic i j l (leOfHom e) (leOfHom e')))).symm }
     naturality Δ Δ' θ := by
      ext x
      refine CategoryTheory.Functor.ext (fun i => rfl) fun i j e => ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine congrArg (CategoryTheory.Quotient.functor _).map ?_
      apply Subtype.ext
      exact x.f_zero_congr _ _ _ _ _ _ },
    isIso_hoFunctor_map fun a => ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The map from the differential graded nerve of `C` to the nerve of the homotopy category of `C`
that identifies the homotopy category of the former with that of `C`: an edge `i ≤ j` of a simplex
goes to the homotopy class of its cycle.

See more: lurie-ha p.81 ; lurie-ha p.83
Convention: the isomorphism between the two homotopy categories is given as the map to the nerve of the second that induces it, a category being the homotopy category of its nerve. -/
def dgNerveToHomotopyCategory : dgNerve k C ⟶ nerve (HomotopyCategory k C) :=
  (hoDGNerve k C).1

end InfinityCat
