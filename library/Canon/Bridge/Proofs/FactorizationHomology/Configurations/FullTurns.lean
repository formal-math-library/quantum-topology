/-
Paths of tuples of points up to full turns of neighbours.
-/
import Canon.Other.Proofs.Lemmas.FactorizationHomology.HalfPlaneTuples

/-!
# Motions of points up to full turns of neighbours

A functor on the fundamental groupoid of the tuples of distinct points of the upper half plane
that sends the full turns of neighbours of standard tuples to identities sees only the ends of a
path.  The proof compares every path with the motion through the layered tuples, in which the
`i`-th point has height `i + 1` and which form a convex set.

## Main results

* `FactorizationHomology.Bridge.map_eq_of_fullTurns`
-/

open CategoryTheory Set Topology
open Canon Canon.HalfPlaneTuple
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

/-- The morphism of the fundamental groupoid of a path. -/
abbrev pathClass {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)

theorem pathClass_eq {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : pathClass p = pathClass q :=
  (FundamentalGroupoid.fromPath_eq_iff_homotopic p q).2 h

theorem pathClass_trans {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path a b)
    (q : Path b c) : pathClass (p.trans q) = pathClass p ≫ pathClass q :=
  rfl

theorem pathClass_symm {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    pathClass p.symm = Groupoid.inv (pathClass p) :=
  rfl

theorem pathClass_refl {X : Type*} [TopologicalSpace X] (a : X) :
    pathClass (Path.refl a) = 𝟙 (FundamentalGroupoid.mk a) :=
  rfl

variable {r : ℕ} {ν : Equiv.Perm (Fin r)} {S : Set (Fin r → ℂ)}

/-- The straight path between two tuples in a convex set of tuples. -/
def segmentIn (hS : Convex ℝ S) (hS' : ∀ z ∈ S, Function.Injective z ∧ ∀ i, 0 < (z i).im)
    {a b : HalfPlaneTuple r} (ha : a.1 ∈ S) (hb : b.1 ∈ S) : Path a b where
  toFun t := ⟨AffineMap.lineMap a.1 b.1 (t : ℝ), hS' _ (hS.lineMap_mem ha hb t.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem segmentIn_mem (hS : Convex ℝ S) (hS' : ∀ z ∈ S, Function.Injective z ∧ ∀ i, 0 < (z i).im)
    {a b : HalfPlaneTuple r} (ha : a.1 ∈ S) (hb : b.1 ∈ S) (t : I) :
    (segmentIn hS hS' ha hb t).1 ∈ S :=
  hS.lineMap_mem ha hb t.2

/-- Paths in one convex set of tuples with the same ends are homotopic. -/
theorem homotopic_of_mem_convex (hS : Convex ℝ S)
    (hS' : ∀ z ∈ S, Function.Injective z ∧ ∀ i, 0 < (z i).im) {a b : HalfPlaneTuple r}
    (p q : Path a b) (hp : ∀ t, (p t).1 ∈ S) (hq : ∀ t, (q t).1 ∈ S) : p.Homotopic q := by
  have := hS.contractibleSpace ⟨a.1, by simpa using hp 0⟩
  let Φ : C(S, HalfPlaneTuple r) :=
    ⟨fun z => ⟨z.1, hS' z.1 z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let lift (w : Path a b) (hw : ∀ t, (w t).1 ∈ S) :
      Path (⟨a.1, by simpa using hw 0⟩ : S) ⟨b.1, by simpa using hw 1⟩ :=
    { toFun := fun t => ⟨(w t).1, hw t⟩
      continuous_toFun := (continuous_subtype_val.comp w.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val w.source :)
      target' := Subtype.ext (congrArg Subtype.val w.target :) }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map Φ

theorem forall_trans {X : Type*} [TopologicalSpace X] {P : X → Prop} {a b c : X} {p : Path a b}
    {q : Path b c} (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) (t : I) : P (p.trans q t) := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- The tuples whose lexicographic order is `ν`. -/
def orderCell (ν : Equiv.Perm (Fin r)) : Set (Fin r → ℂ) :=
  {z | (∀ i, 0 < (z i).im) ∧ StrictMono fun a => lexKey (z (ν a))}

theorem convex_orderCell (ν : Equiv.Perm (Fin r)) : Convex ℝ (orderCell ν) := by
  rintro z ⟨hz, hz'⟩ w ⟨hw, hw'⟩ s t hs ht hst
  refine ⟨fun i => ?_, fun a b hab => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul,
      Complex.im_ofReal_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · simp_all [hw i]
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' (hz i)) (mul_nonneg ht (hw i).le)
  · have h1 := lexKey_lt_lexKey.1 (hz' hab)
    have h2 := lexKey_lt_lexKey.1 (hw' hab)
    simp only [lexKey_lt_lexKey, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · simp_all
    rcases ht.eq_or_lt with rfl | ht'
    · simp_all
    rcases h1 with h1 | ⟨h1, h1'⟩
    · exact .inl (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hs')
        (mul_le_mul_of_nonneg_left (h2.elim le_of_lt fun h => h.1.le) ht))
    rcases h2 with h2 | ⟨h2, h2'⟩
    · exact .inl (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le hs)
        (mul_lt_mul_of_pos_left h2 ht'))
    · exact .inr ⟨by rw [h1, h2], add_lt_add (mul_lt_mul_of_pos_left h1' hs')
        (mul_lt_mul_of_pos_left h2' ht')⟩

theorem orderCell_spec {z : Fin r → ℂ} (hz : z ∈ orderCell ν) :
    Function.Injective z ∧ ∀ i, 0 < (z i).im := by
  refine ⟨fun i j e => ?_, hz.1⟩
  obtain ⟨a, rfl⟩ := ν.surjective i
  obtain ⟨b, rfl⟩ := ν.surjective j
  exact congrArg ν (hz.2.injective (congrArg lexKey e))

/-- The lexicographic order of a tuple. -/
def lexOrder (a : HalfPlaneTuple r) : Equiv.Perm (Fin r) :=
  Tuple.sort fun i => lexKey (a.1 i)

theorem mem_orderCell_lexOrder (a : HalfPlaneTuple r) : a.1 ∈ orderCell (lexOrder a) :=
  ⟨a.2.2, (Tuple.monotone_sort _).strictMono_of_injective
    ((lexKey_injective.comp a.2.1).comp (Equiv.injective _))⟩

theorem lexOrder_eq {a : HalfPlaneTuple r} (h : a.1 ∈ orderCell ν) : lexOrder a = ν := by
  have e := Tuple.unique_monotone (f := fun i => lexKey (a.1 i))
    (mem_orderCell_lexOrder a).2.monotone h.2.monotone
  exact Equiv.ext fun i => a.2.1 (lexKey_injective (congrFun e i))

theorem mem_orderCell_of_strictlyOrdered {a : HalfPlaneTuple r} (h : StrictlyOrdered ν a.1) :
    a.1 ∈ orderCell ν :=
  ⟨a.2.2, fun _ _ hab => lexKey_lt_lexKey.2 (.inl (h hab))⟩

/-- The tuples whose `i`-th point has height `i + 1`. -/
def layers (r : ℕ) : Set (Fin r → ℂ) :=
  {z | ∀ i, (z i).im = (i : ℕ) + 1}

theorem convex_layers (r : ℕ) : Convex ℝ (layers r) := fun z hz w hw s t _ _ hst i => by
  simp [hz i, hw i, ← add_mul, hst]

theorem layers_spec {z : Fin r → ℂ} (hz : z ∈ layers r) :
    Function.Injective z ∧ ∀ i, 0 < (z i).im :=
  ⟨fun i j e => Fin.ext (by
    have := congrArg Complex.im e
    rw [hz i, hz j] at this
    exact_mod_cast add_right_cancel this), fun i => by rw [hz i]; positivity⟩

/-- The layered tuple of an order. -/
def layer (ν : Equiv.Perm (Fin r)) : HalfPlaneTuple r :=
  ⟨fun i => ⟨(ν.symm i : ℕ), (i : ℕ) + 1⟩, layers_spec fun _ => rfl⟩

theorem layer_mem_layers (ν : Equiv.Perm (Fin r)) : (layer ν).1 ∈ layers r := fun _ => rfl

theorem strictlyOrdered_layer (ν : Equiv.Perm (Fin r)) : StrictlyOrdered ν (layer ν).1 :=
  fun a b hab => by simpa [layer] using hab

/-- The straight path to the layered tuple of the same order. -/
def toLayer (a : HalfPlaneTuple r) : Path a (layer (lexOrder a)) :=
  segmentIn (convex_orderCell _) (fun _ => orderCell_spec) (mem_orderCell_lexOrder a)
    (mem_orderCell_of_strictlyOrdered (strictlyOrdered_layer _))

theorem toLayer_mem (a : HalfPlaneTuple r) (t : I) : (toLayer a t).1 ∈ orderCell (lexOrder a) :=
  segmentIn_mem (convex_orderCell _) _ _ _ t

theorem strictlyOrdered_toLayer {a : HalfPlaneTuple r} (h : StrictlyOrdered ν a.1) (t : I) :
    StrictlyOrdered ν (toLayer a t).1 := by
  obtain rfl := lexOrder_eq (mem_orderCell_of_strictlyOrdered h)
  intro c d hcd
  show ((AffineMap.lineMap a.1 (layer (lexOrder a)).1 (t : ℝ) : Fin r → ℂ) (lexOrder a c)).re <
    ((AffineMap.lineMap a.1 (layer (lexOrder a)).1 (t : ℝ) : Fin r → ℂ) (lexOrder a d)).re
  have h' := strictlyOrdered_layer (lexOrder a) hcd
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul]
  rcases t.2.1.eq_or_lt with e | e
  · simpa [← e] using h hcd
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h hcd).le (sub_nonneg.2 t.2.2))
      (mul_lt_mul_of_pos_left h' e)

/-- The motion through the layers between two tuples. -/
def layerPath (a b : HalfPlaneTuple r) : Path a b :=
  (toLayer a).trans ((segmentIn (convex_layers r) (fun _ => layers_spec)
    (layer_mem_layers (lexOrder a)) (layer_mem_layers (lexOrder b))).trans (toLayer b).symm)

theorem pathClass_layerPath (a b : HalfPlaneTuple r) : pathClass (layerPath a b) =
    pathClass (toLayer a) ≫ pathClass (segmentIn (convex_layers r) (fun _ => layers_spec)
      (layer_mem_layers (lexOrder a)) (layer_mem_layers (lexOrder b))) ≫
      Groupoid.inv (pathClass (toLayer b)) :=
  rfl

theorem layerPath_comp (a b c : HalfPlaneTuple r) :
    pathClass (layerPath a b) ≫ pathClass (layerPath b c) = pathClass (layerPath a c) := by
  simp only [pathClass_layerPath, Category.assoc]
  rw [← Category.assoc (Groupoid.inv _), Groupoid.inv_comp, Category.id_comp]
  congr 1
  rw [← Category.assoc, ← pathClass_trans]
  congr 1
  exact pathClass_eq (homotopic_of_mem_convex (convex_layers r) (fun _ => layers_spec) _ _
    (forall_trans (P := fun z : HalfPlaneTuple r => z.1 ∈ layers r) (segmentIn_mem _ _ _ _) (segmentIn_mem _ _ _ _))
    (segmentIn_mem _ _ _ _))

theorem layerPath_self (a : HalfPlaneTuple r) : pathClass (layerPath a a) = 𝟙 _ := by
  have h := layerPath_comp a a a
  calc pathClass (layerPath a a) = (Groupoid.inv (pathClass (layerPath a a)) ≫
        pathClass (layerPath a a)) ≫ pathClass (layerPath a a) := by simp
    _ = 𝟙 _ := by rw [Category.assoc, h, Groupoid.inv_comp]

variable {C : Type*} [Category C] (F : FundamentalGroupoid (HalfPlaneTuple r) ⥤ C)

/-- The morphisms that the functor does not tell from the motion through the layers. -/
def layered : MorphismProperty (FundamentalGroupoid (HalfPlaneTuple r)) :=
  fun x y f => F.map f = F.map (pathClass (layerPath x.as y.as))

instance : (layered F).IsMultiplicative where
  id_mem x := congrArg F.map (layerPath_self x.as).symm
  comp_mem {x y z} f g hf hg := by
    show F.map (f ≫ g) = _
    rw [← layerPath_comp x.as y.as z.as, F.map_comp, F.map_comp, hf, hg]

theorem layered_inv {x y : FundamentalGroupoid (HalfPlaneTuple r)} (f : x ⟶ y)
    (hf : layered F f) : layered F (Groupoid.inv f) := by
  have h : Groupoid.inv (pathClass (layerPath x.as y.as)) = pathClass (layerPath y.as x.as) := by
    rw [← Category.comp_id (Groupoid.inv _), ← layerPath_self x.as,
      ← layerPath_comp x.as y.as x.as, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  show F.map (Groupoid.inv f) = _
  rw [← h, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv, Functor.map_inv]
  exact IsIso.inv_eq_inv.2 hf

theorem holdsAlong_keepsOrder {a b : HalfPlaneTuple r} (p : Path a b) (hp : KeepsOrder p) :
    HoldsAlong (layered F) p := by
  have hmem (t : I) : (p t).1 ∈ orderCell (lexOrder a) :=
    ⟨(p t).2.2, fun c d hcd => hp t _ _ ((mem_orderCell_lexOrder a).2 hcd)⟩
  have hb : lexOrder b = lexOrder a := lexOrder_eq (by simpa using hmem 1)
  refine congrArg F.map (pathClass_eq (homotopic_of_mem_convex (convex_orderCell _)
    (fun _ => orderCell_spec) p _ hmem (forall_trans (P := fun z : HalfPlaneTuple r => z.1 ∈ orderCell (lexOrder a))
      (toLayer_mem a) (forall_trans (P := fun z : HalfPlaneTuple r => z.1 ∈ orderCell (lexOrder a)) (fun t => ?_)
        fun t => ?_))))
  · show AffineMap.lineMap (layer (lexOrder a)).1 (layer (lexOrder b)).1 (t : ℝ) ∈ _
    rw [hb, AffineMap.lineMap_same_apply]
    exact mem_orderCell_of_strictlyOrdered (strictlyOrdered_layer _)
  · rw [Path.symm_apply, ← hb]
    exact toLayer_mem b _

/-- The half turn in which the point of the smaller index passes below is layered. -/
theorem holdsAlong_halfTurn_of_lt {m m' : Fin r} (hm : (m' : ℕ) = m + 1) (hlt : ν m < ν m') :
    HoldsAlong (layered F) (halfTurn ν m m' hm) := by
  have hne : m < m' := Fin.lt_def.2 (by omega)
  refine congrArg F.map (pathClass_eq (homotopic_of_mem_crossingCell hm _ _
    (fun t => halfTurnPoint_mem hm t) (forall_trans (P := fun z : HalfPlaneTuple r => z.1 ∈ crossingCell ν m m')
      (fun t => ?_) (forall_trans (P := fun z : HalfPlaneTuple r => z.1 ∈ crossingCell ν m m') (fun t => ?_)
        fun t => ?_))))
  · exact (strictlyOrdered_toLayer (strictlyOrdered_standard ν) t).mem_crossingCell
      (toLayer _ t).2.2 hne
  · have e := lexOrder_eq (mem_orderCell_of_strictlyOrdered (strictlyOrdered_standard ν))
    have e' := lexOrder_eq (mem_orderCell_of_strictlyOrdered
      (strictlyOrdered_standard (ν * Equiv.swap m m')))
    have hL : AffineMap.lineMap (layer ν).1 (layer (ν * Equiv.swap m m')).1 (t : ℝ) ∈ layers r :=
      (convex_layers r).lineMap_mem (layer_mem_layers _) (layer_mem_layers _) t.2
    show AffineMap.lineMap (layer (lexOrder (standard ν))).1
      (layer (lexOrder (standard (ν * Equiv.swap m m')))).1 (t : ℝ) ∈ _
    rw [e, e']
    refine ⟨fun i => (layers_spec hL).2 i, fun c d hcd hcd' => ?_, fun _ => ?_⟩
    · have h2 : Equiv.swap m m' c < Equiv.swap m m' d := by
        have : (c : ℕ) < d := hcd
        simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def] at hcd' ⊢
        split_ifs <;> omega
      simp only [layer, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
        Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Equiv.Perm.mul_def,
        Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.symm_apply_apply]
      have h1 : ((c : ℕ) : ℝ) < (d : ℕ) := by exact_mod_cast hcd
      have h2' : ((Equiv.swap m m' c : ℕ) : ℝ) < (Equiv.swap m m' d : ℕ) := by exact_mod_cast h2
      rcases t.2.1.eq_or_lt with h | h
      · simpa [← h] using h1
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 t.2.2))
          (mul_lt_mul_of_pos_left h2' h)
    · rw [hL, hL]
      exact_mod_cast Nat.add_lt_add_right (show ((ν m : ℕ)) < ν m' from hlt) 1
  · rw [Path.symm_apply]
    exact (strictlyOrdered_toLayer (strictlyOrdered_standard _) _).mem_crossingCell_swap hm
      (toLayer _ _).2.2

/-- A property of paths of tuples holds on all of them as soon as it holds on the paths that
keep an order and on the half turns of neighbours. -/
theorem holdsAlong_of_cells_of_halfTurns
    {W : MorphismProperty (FundamentalGroupoid (HalfPlaneTuple r))} [W.IsMultiplicative]
    (hinv : ∀ {x y : FundamentalGroupoid (HalfPlaneTuple r)} (f : x ⟶ y),
      W f → W (Groupoid.inv f))
    (hcell : ∀ {a b : HalfPlaneTuple r} (p : Path a b), KeepsOrder p → HoldsAlong W p)
    (hturn : ∀ ν m m' hm, HoldsAlong W (halfTurn (r := r) ν m m' hm))
    {a b : HalfPlaneTuple r} (p : Path a b) : HoldsAlong W p := by
  have hδ : ∀ z : HalfPlaneTuple r, ∃ δ > (0 : ℝ), ∀ i, δ < (z.1 i).im ∧
      ∀ j, i ≠ j → 2 * δ ≤ dist (z.1 i) (z.1 j) := fun z => by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < (z.1 i).im ∧
        ∀ j, i ≠ j → 2 * δ ≤ dist (z.1 i) (z.1 j) :=
      (Filter.eventually_all.2 fun i =>
        ((eventually_lt_nhds (z.2.2 i)).filter_mono nhdsWithin_le_nhds).and
          (Filter.eventually_all.2 fun j => by
            by_cases hij : i = j
            · exact Filter.Eventually.of_forall fun _ h => absurd hij h
            · have hd := dist_pos.2 (z.2.1.ne hij)
              exact ((eventually_le_nhds (half_pos hd)).filter_mono nhdsWithin_le_nhds).mono
                fun _ h _ => by linarith))
    obtain ⟨δ, h1, h2⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨δ, h1, h2⟩
  choose δ hδ0 hδ using hδ
  set box : HalfPlaneTuple r → Set (Fin r → ℂ) := fun z => {w | ∀ i, dist (w i) (z.1 i) < δ z}
  have hbox : ∀ z, Convex ℝ (box z) := fun z w hw w' hw' u v hu hv huv i =>
    convex_ball (z.1 i) (δ z) (hw i) (hw' i) hu hv huv
  have hbox' : ∀ z, ∀ w ∈ box z, Function.Injective w ∧ ∀ i, 0 < (w i).im := fun z w hw => by
    refine ⟨fun i j e => ?_, fun i => ?_⟩
    · by_contra hij
      have := dist_triangle (z.1 i) (w i) (z.1 j)
      rw [dist_comm (z.1 i) (w i)] at this
      linarith [(hδ z i).2 j hij, hw i, e ▸ hw j]
    · have h1 : |((w i) - z.1 i).im| < δ z :=
        (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using hw i)
      rw [Complex.sub_im, abs_lt] at h1
      linarith [(hδ z i).1]
  refine HoldsAlong.of_short (fun z => Subtype.val ⁻¹' box z) (fun z => ?_)
    (fun z a b p hp => ?_) p
  · refine (IsOpen.preimage continuous_subtype_val ?_).mem_nhds fun i => by simpa using hδ0 z
    simp only [box, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
  suffices key : ∀ (s : Finset (Fin r)) {a b : HalfPlaneTuple r} (ha : a.1 ∈ box z)
      (hb : b.1 ∈ box z), (∀ i ∉ s, a.1 i = b.1 i) →
        HoldsAlong W (segmentIn (hbox z) (hbox' z) ha hb) by
    have hp' : ∀ t, (p t).1 ∈ box z := fun t => hp ⟨t, rfl⟩
    exact HoldsAlong.of_homotopic
      (homotopic_of_mem_convex (hbox z) (hbox' z) p _ hp' (segmentIn_mem _ _ _ _))
      (key Finset.univ (a := a) (b := b) (by simpa using hp' 0) (by simpa using hp' 1)
        (by simp))
  intro s
  induction s using Finset.induction with
  | empty =>
    intro a b ha hb hab
    obtain rfl : a = b := Subtype.ext (funext fun i => hab i (Finset.notMem_empty i))
    exact HoldsAlong.of_homotopic (homotopic_of_mem_convex (hbox z) (hbox' z) _ (Path.refl a)
      (segmentIn_mem _ _ _ _) fun _ => ha) (HoldsAlong.refl a)
  | @insert j s _ ih =>
    intro a b ha hb hab
    set c' := Function.update a.1 j (b.1 j)
    have hc : c' ∈ box z := fun i => by
      rcases eq_or_ne i j with rfl | hi
      · simpa [c'] using hb i
      · simpa [c', hi] using ha i
    set c : HalfPlaneTuple r := ⟨c', hbox' z c' hc⟩
    have hmove : HoldsAlong W (segmentIn (hbox z) (hbox' z) ha (b := c) hc) := by
      refine holdsAlong_move hinv hcell hturn _ (w := a.1) (j := j)
        (γ := fun t => AffineMap.lineMap (a.1 j) (b.1 j) (t : ℝ)) (by fun_prop) (fun t => ?_)
        (convex_ball (z.1 j) (δ z)) (fun t => (convex_ball _ _).lineMap_mem (ha j) (hb j) t.2)
        (fun w hw => ?_) fun w hw i hi e => ?_
      · funext i
        show (AffineMap.lineMap a.1 c' (t : ℝ) : Fin r → ℂ) i = _
        rcases eq_or_ne i j with rfl | hi <;>
          simp [c', AffineMap.lineMap_apply_module, *]
        ring
      · have h1 : |(w - z.1 j).im| < δ z :=
          (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using hw)
        rw [Complex.sub_im, abs_lt] at h1
        linarith [(hδ z j).1]
      · have := dist_triangle (z.1 i) (a.1 i) (z.1 j)
        rw [dist_comm (z.1 i) (a.1 i)] at this
        linarith [(hδ z i).2 j hi, ha i, e ▸ Metric.mem_ball.1 hw]
    refine HoldsAlong.of_homotopic (homotopic_of_mem_convex (hbox z) (hbox' z) _ _
      (segmentIn_mem _ _ _ _) (forall_trans (P := fun y : HalfPlaneTuple r => y.1 ∈ box z)
        (segmentIn_mem (hbox z) (hbox' z) ha (b := c) hc) (segmentIn_mem _ _ _ _)))
      (hmove.trans (ih hc hb fun i hi => ?_))
    rcases eq_or_ne i j with rfl | hij
    · simp [c, c']
    · simpa [c, c', hij] using hab i (by simp [hij, hi])

/-- A functor that sends the full turns of neighbours to identities does not tell apart paths
with the same ends. -/
theorem map_eq_of_fullTurns
    (hfull : ∀ (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1),
      F.map (pathClass (halfTurn ν m m' hm)) ≫
        F.map (pathClass ((halfTurn (ν * Equiv.swap m m') m m' hm).cast rfl (by simp [mul_assoc]))) =
        𝟙 (F.obj ⟨standard ν⟩))
    {x y : FundamentalGroupoid (HalfPlaneTuple r)} (f g : x ⟶ y) : F.map f = F.map g := by
  have hturn : ∀ ν m m' hm, HoldsAlong (layered F) (halfTurn (r := r) ν m m' hm) := by
    intro ν m m' hm
    have hne : m ≠ m' := fun e => by simp [e] at hm
    rcases lt_or_gt_of_ne (ν.injective.ne hne) with h | h
    · exact holdsAlong_halfTurn_of_lt F hm h
    have hback : HoldsAlong (layered F)
        ((halfTurn (ν * Equiv.swap m m') m m' hm).cast rfl
          (by simp [mul_assoc] : standard ν = standard (ν * Equiv.swap m m' * Equiv.swap m m'))) :=
      HoldsAlong.pathCast rfl _ (holdsAlong_halfTurn_of_lt F hm (by simpa using h))
    set q := (halfTurn (ν * Equiv.swap m m') m m' hm).cast rfl
      (by simp [mul_assoc] : standard ν = standard (ν * Equiv.swap m m' * Equiv.swap m m'))
    have h1 : F.map (pathClass (halfTurn ν m m' hm)) = F.map (Groupoid.inv (pathClass q)) := by
      rw [← Category.comp_id (F.map (pathClass (halfTurn ν m m' hm))), ← F.map_id,
        ← Groupoid.comp_inv (pathClass q), F.map_comp, ← Category.assoc, hfull ν m m' hm,
        Category.id_comp]
    exact h1.trans (layered_inv F _ hback)
  have hall : ∀ {a b : HalfPlaneTuple r} (p : Path a b), HoldsAlong (layered F) p := fun p =>
    holdsAlong_of_cells_of_halfTurns (layered_inv F) (holdsAlong_keepsOrder F) hturn p
  induction f using Quotient.inductionOn with
  | _ p =>
    induction g using Quotient.inductionOn with
    | _ q => exact Eq.trans (hall p) (Eq.symm (hall q))

end FactorizationHomology.Bridge

end
