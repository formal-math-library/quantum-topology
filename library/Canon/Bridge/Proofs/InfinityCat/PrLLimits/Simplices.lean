import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Lengthening simplices

In a quasicategory a simplex is lengthened by an edge out of its last vertex, compatibly with a
given lengthening of a face through that vertex, and its last edge is refined by a triangle on it.
With these steps chains of objects with factored edges become diagrams on the natural numbers.

## Main results

* `InfinityCat.exists_lengthening`: one more vertex at the end.
* `InfinityCat.exists_refinement`: a vertex inserted in the last edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- The map of standard simplices of a monotone map of their vertices. -/
noncomputable abbrev orderSimplexMap {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) :
    (Δ[a] : SSet.{u}) ⟶ Δ[b] :=
  SSet.stdSimplex.map (SimplexCategory.mkHom f)

/-- Maps of standard simplices compose by their maps of vertices. -/
theorem simplexMap_comp {a b c : ℕ} (f : Fin (a + 1) →o Fin (b + 1))
    (g : Fin (b + 1) →o Fin (c + 1)) :
    orderSimplexMap.{u} f ≫ orderSimplexMap g = orderSimplexMap (g.comp f) :=
  (Functor.map_comp SSet.stdSimplex (SimplexCategory.mkHom f) (SimplexCategory.mkHom g)).symm

/-- A map of standard simplices with a retraction `g` along which nothing increases is right
anodyne. -/
theorem rightAnodyne_simplexMap {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1))
    (g : Fin (b + 1) →o Fin (a + 1)) (hgf : ∀ i, g (f i) = i) (hfg : ∀ i, i ≤ f (g i)) :
    SSet.rightAnodyne (orderSimplexMap.{u} f) := by
  have hid : orderSimplexMap.{u} f ≫ orderSimplexMap g = 𝟙 _ := by
    refine (simplexMap_comp _ _).trans (Eq.trans ?_ (CategoryTheory.Functor.map_id _ _))
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hgf)))
  have : Mono (orderSimplexMap.{u} f) := mono_of_mono_fac hid
  let H : (Δ[b] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[b] :=
    mapOfPair ⟨fun x => if x.2 = 0 then x.1 else f (g x.1), fun x y h => by
      dsimp only
      split_ifs with hx hy hy
      · exact h.1
      · exact h.1.trans (hfg _)
      · exact absurd (le_antisymm (h.2.trans hy.le) (Fin.zero_le _)) hx
      · exact f.monotone (g.monotone h.1)⟩
  have hR := rightAnodyne_of_deformation (Subcomplex.range (orderSimplexMap.{u} f)) H
    (by ext d z; exact SSet.stdSimplex.ext _ _ fun _ => rfl) (by
      rintro d ⟨z, t⟩ hz
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with ht | ⟨y, rfl⟩
      · refine ⟨(orderSimplexMap g).app d z, SSet.stdSimplex.ext _ _ fun l => ?_⟩
        have : SSet.stdSimplex.asOrderHom t l = 1 := by
          have h1 := (mem_horn_one_iff (Fin.last 1) 0 (by decide) _).1 ht l
          exact h1
        refine (if_neg fun h => ?_).symm
        exact absurd (this.symm.trans h) (by decide)
      · refine ⟨y, SSet.stdSimplex.ext _ _ fun l => ?_⟩
        change f (SSet.stdSimplex.asOrderHom y l) = if _ then f (SSet.stdSimplex.asOrderHom y l) else f (g (f _))
        rw [hgf]; split_ifs <;> rfl)
  rw [← Subfunctor.toRange_ι (orderSimplexMap.{u} f)]
  exact (MorphismProperty.cancel_left_of_respectsIso rightAnodyne _ _).2 hR

/-- The inclusion of the last vertex is right anodyne. -/
theorem rightAnodyne_lastVertex (n : ℕ) :
    SSet.rightAnodyne (orderSimplexMap.{u} (a := 0) (OrderHom.const _ (Fin.last n))) :=
  rightAnodyne_simplexMap _ (OrderHom.const _ 0) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    fun i => Fin.le_last i

/-- The monotone map adding a last vertex on both sides. -/
def addLast {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : Fin (a + 2) →o Fin (b + 2) where
  toFun i := if h : i.1 ≤ a then (f ⟨i.1, Nat.lt_succ_of_le h⟩).castSucc else Fin.last _
  monotone' i j h := by
    dsimp only
    split_ifs with hi hj hj
    · exact Fin.castSucc_le_castSucc_iff.2 (f.monotone h)
    · exact Fin.le_last _
    · exact absurd ((Fin.le_def.1 h).trans hj) hi
    · exact le_rfl

/-- On the old vertices the lengthened map is the given one. -/
theorem addLast_of_le {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (i : Fin (a + 2)) (h : i.1 ≤ a) :
    (addLast f i).1 = (f ⟨i.1, Nat.lt_succ_of_le h⟩).1 := by
  change (if h : i.1 ≤ a then (f ⟨i.1, Nat.lt_succ_of_le h⟩).castSucc else Fin.last _).1 = _
  rw [dif_pos h]; rfl

/-- The new vertex goes to the new vertex. -/
theorem addLast_of_not_le {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (i : Fin (a + 2))
    (h : ¬i.1 ≤ a) : (addLast f i).1 = b + 1 := by
  change (if h : i.1 ≤ a then (f ⟨i.1, Nat.lt_succ_of_le h⟩).castSucc else Fin.last _).1 = _
  rw [dif_neg h]; rfl

/-- The monotone map to `Fin 2` that is `0` below `k`. -/
def stepMap (a k : ℕ) : Fin (a + 1) →o Fin 2 where
  toFun i := if i.1 < k then 0 else 1
  monotone' i j h := by
    have := Fin.le_def.1 h
    dsimp only
    split_ifs <;> first
      | exact le_rfl
      | exact Fin.zero_le _
      | (exfalso; omega)

/-- The path of vertices `(i, 0)` continued to `(n, 1)`. -/
noncomputable def addTop (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  lift (orderSimplexMap ⟨fun i => ⟨min i.1 n, by omega⟩,
      fun i j h => Fin.le_def.2 (min_le_min_right n (Fin.le_def.1 h))⟩)
    (orderSimplexMap (stepMap _ (n + 1)))

/-- The last edge of a simplex. -/
noncomputable def lastEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
  orderSimplexMap ⟨fun i => ⟨n + i.1, by omega⟩, fun i j h =>
    Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) n)⟩

/-- A simplex lengthened along a right anodyne face through its last vertex, compatibly with a
cocone on the face. -/
theorem exists_lengthening [Quasicategory X] {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1))
    (hφ : SSet.rightAnodyne (orderSimplexMap.{u} φ)) (hlast : φ (Fin.last m) = Fin.last n)
    (F : Δ[n] ⟶ X) {y : X _⦋0⦌} (c : Δ[m] ⊗ Δ[1] ⟶ X) (hc₀ : ι₀ ≫ c = orderSimplexMap φ ≫ F)
    (hc₁ : ι₁ ≫ c = SSet.const y) :
    ∃ G : Δ[n + 1] ⟶ X, SSet.stdSimplex.δ (Fin.last _) ≫ G = F ∧
      orderSimplexMap (addLast φ) ≫ G = addTop m ≫ c ∧ lastEdge n ≫ G = lastEdge m ≫ addTop m ≫ c := by
  have : Mono (orderSimplexMap.{u} φ) := rightAnodyne_le_monomorphisms _ hφ
  obtain ⟨k, hk₀, -, hkc⟩ := exists_cylinder_extension_rightAnodyne _ hφ F hc₀ hc₁
  have hadd : orderSimplexMap (addLast φ) ≫ addTop n = addTop m ≫ (orderSimplexMap.{u} φ ▷ Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [addTop, Category.assoc, lift_fst, lift_snd, whiskerRight_fst, whiskerRight_snd,
        lift_fst_assoc, simplexMap_comp] <;>
      refine congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    · refine Fin.ext ?_
      change min (addLast φ i).1 n = (φ ⟨min i.1 m, _⟩).1
      by_cases h : i.1 ≤ m
      · simp only [addLast_of_le φ i h, min_eq_left h]
        exact min_eq_left (Nat.le_of_lt_succ (φ _).2)
      · simp only [addLast_of_not_le φ i h, min_eq_right (le_of_not_ge h),
          min_eq_right (Nat.le_succ n)]
        exact (congrArg Fin.val hlast).symm
    · change (if (addLast φ i).1 < n + 1 then (0 : Fin 2) else 1) = if i.1 < m + 1 then 0 else 1
      by_cases h : i.1 ≤ m
      · exact (if_pos ((addLast_of_le φ i h).trans_lt (φ _).isLt)).trans
          (if_pos (Nat.lt_succ_of_le h)).symm
      · exact (if_neg (fun h' => absurd ((addLast_of_not_le φ i h).symm.trans_lt h') (lt_irrefl _))).trans
          (if_neg (fun h' => h (Nat.le_of_lt_succ h'))).symm
  refine ⟨addTop n ≫ k, ?_, by rw [reassoc_of% hadd, hkc], ?_⟩
  · rw [← Category.assoc, ← hk₀]
    refine congrArg (· ≫ k) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> ext d z <;>
      refine SSet.stdSimplex.ext _ _ fun j => Fin.ext ?_
    · change min ((Fin.last (n + 1)).succAbove (SSet.stdSimplex.asOrderHom z j)).1 n =
        (SSet.stdSimplex.asOrderHom z j).1
      rw [Fin.succAbove_last]
      exact min_eq_left (Nat.le_of_lt_succ (SSet.stdSimplex.asOrderHom z j).2)
    · change (if ((Fin.last (n + 1)).succAbove (SSet.stdSimplex.asOrderHom z j)).1 < n + 1
        then (0 : Fin 2) else 1).1 = 0
      rw [Fin.succAbove_last]
      exact congrArg Fin.val (if_pos (c := ((SSet.stdSimplex.asOrderHom z j).castSucc).1 < n + 1)
        (SSet.stdSimplex.asOrderHom z j).isLt)
  · rw [← hkc, ← reassoc_of% hadd]
    simp only [← Category.assoc]
    refine congrArg (fun t => (t ≫ addTop n) ≫ k) ?_
    simp only [lastEdge, simplexMap_comp]
    refine congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    refine Fin.ext ?_
    change n + i.1 = (addLast φ ⟨m + i.1, _⟩).1
    have hi : i.1 < 2 := i.2
    obtain h | h : i.1 = 0 ∨ i.1 = 1 := by omega
    · rw [addLast_of_le φ _ (show m + i.1 ≤ m by omega)]
      simp only [h, add_zero]
      exact (congrArg Fin.val hlast).symm
    · rw [addLast_of_not_le φ _ (show ¬m + i.1 ≤ m by omega)]
      exact congrArg (n + ·) h

/-- A left fibration lifts a triangle from a lift of its long edge. -/
theorem leftFibrations.exists_lift_longEdge {E T : SSet.{u}} {p : E ⟶ T} (hp : leftFibrations p)
    (w : Δ[1] ⟶ E) (τ : Δ[2] ⟶ T) (h : SSet.stdSimplex.δ 1 ≫ τ = w ≫ p) :
    ∃ W : Δ[2] ⟶ E, SSet.stdSimplex.δ 1 ≫ W = w ∧ W ≫ p = τ := by
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have ht : SSet.stdSimplex.δ (1 : Fin 2) ≫ t = (ι₀ : (Δ[0] : SSet.{u}) ⟶ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.comp_id, ι₀_snd, SSet.stdSimplex.δ_one_eq_const]
  obtain ⟨L, hLp, hL₀⟩ := hp.exists_homotopy_lift₀ (snd Δ[0] Δ[1] ≫ SSet.stdSimplex.δ 2 ≫ τ)
    (SSet.stdSimplex.δ 1 ≫ w) (by
      rw [Category.assoc, ← h, ← ht, Category.assoc]
      dsimp only [t]
      rw [lift_snd_assoc, Category.id_comp]
      simp only [← Category.assoc]
      refine congrArg (· ≫ τ) ?_
      ext d z
      exact SSet.stdSimplex.ext _ _ fun j =>
        (show ∀ c : Fin 1, (1 : Fin 3).succAbove ((1 : Fin 2).succAbove c) =
          (2 : Fin 3).succAbove ((1 : Fin 2).succAbove c) by decide) _)
  let u := horn₂₀.isPushout.{u}.desc (t ≫ L) w (by rw [reassoc_of% ht, hL₀])
  have hu : u ≫ p = Λ[2, 0].ι ≫ τ := horn₂₀.isPushout.{u}.hom_ext
    (by rw [IsPushout.inl_desc_assoc, Category.assoc, hLp, lift_snd_assoc, Category.id_comp,
      horn₂₀.ι₀₁, horn.ι_ι_assoc])
    (by rw [IsPushout.inr_desc_assoc, ← h, horn₂₀.ι₀₂, horn.ι_ι_assoc])
  have := hp _ (leftHornInclusions.intro (n := 1) 0 (by decide))
  have sq : CommSq u Λ[2, 0].ι p τ := ⟨hu⟩
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  rw [← horn.ι_ι.{u} (0 : Fin 3) 1 (by decide), Category.assoc, sq.fac_left]
  exact horn₂₀.isPushout.{u}.inr_desc _ _ _

/-- The vertices of the map collapsing `(Δ[n] ⊗ Δ[1]) ⊗ Δ[1]` onto `Δ[n + 1]`. -/
def collapseVertex (n : ℕ) (a : Fin (n + 1)) (b c : Fin 2) : Fin (n + 2) :=
  if c = 0 then a.castSucc else if b = 0 then (Fin.last n).castSucc else Fin.last _

/-- The collapse is monotone on vertices. -/
theorem collapseVertex_mono {n : ℕ} {a a' : Fin (n + 1)} {b b' c c' : Fin 2} (ha : a ≤ a')
    (hb : b ≤ b') (hc : c ≤ c') : collapseVertex n a b c ≤ collapseVertex n a' b' c' := by
  fin_cases b <;> fin_cases b' <;> fin_cases c <;> fin_cases c' <;> first
    | exact Fin.castSucc_le_castSucc_iff.2 ha
    | exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)
    | exact Fin.le_last _
    | exact le_rfl
    | exact absurd hb (by decide)
    | exact absurd hc (by decide)

/-- A simplex with a vertex inserted in its last edge by a triangle on that edge. -/
theorem exists_refinement [Quasicategory X] {n : ℕ} (F : Δ[n + 1] ⟶ X) (τ : Δ[2] ⟶ X)
    (hτ : SSet.stdSimplex.δ 1 ≫ τ = lastEdge n ≫ F) :
    ∃ G : Δ[n + 2] ⟶ X, SSet.stdSimplex.δ (Fin.last (n + 1)).castSucc ≫ G = F ∧
      orderSimplexMap ⟨fun k => ⟨n + k.1, by omega⟩, fun i j h =>
        Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) n)⟩ ≫ G = τ := by
  let collapse : ((Δ[n] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
    { app := fun d => ↾fun z => SSet.stdSimplex.objMk
        ⟨fun l => collapseVertex n (SSet.stdSimplex.asOrderHom z.1.1 l)
            (SSet.stdSimplex.asOrderHom z.1.2 l) (SSet.stdSimplex.asOrderHom z.2 l),
          fun i j h => collapseVertex_mono ((SSet.stdSimplex.asOrderHom z.1.1).monotone h)
            ((SSet.stdSimplex.asOrderHom z.1.2).monotone h)
            ((SSet.stdSimplex.asOrderHom z.2).monotone h)⟩
      naturality := fun _ _ _ => rfl }
  let p : Δ[n] ⟶ X := SSet.stdSimplex.δ (Fin.last (n + 1)) ≫ F
  let w : Δ[1] ⟶ altSlice p := altSlice.lift (collapse ≫ F) (lastEdge n ≫ F)
    (by
      simp only [p, ← Category.assoc]
      refine congrArg (· ≫ F) ?_
      ext d z
      exact SSet.stdSimplex.ext _ _ fun l =>
        (show ∀ a : Fin (n + 1), collapseVertex n a (SSet.stdSimplex.asOrderHom z.2 l) 0 =
          (Fin.last (n + 1)).succAbove a from fun a => (Fin.succAbove_last_apply a).symm) _)
    (by
      simp only [← Category.assoc]
      refine congrArg (· ≫ F) ?_
      ext d z
      exact SSet.stdSimplex.ext _ _ fun l =>
        (show ∀ b : Fin 2, collapseVertex n (SSet.stdSimplex.asOrderHom z.1 l) b 1 =
          ⟨n + b.1, by omega⟩ from fun b => by
            fin_cases b <;> simp [collapseVertex] <;> rfl) _)
  obtain ⟨W, hWw, hWτ⟩ := leftFibrations.exists_lift_longEdge (altSlice.leftFibrations_forget p)
    w τ (by rw [hτ, altSlice.lift_forget'])
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq W
  rw [altSlice.comp_lift] at hWw
  obtain ⟨hG, -⟩ := altSlice.eq_of_lift_eq hWw
  rw [altSlice.lift_forget'] at hWτ
  subst hWτ
  let ins : (Δ[n + 2] : SSet.{u}) ⟶ (Δ[n] ⊗ Δ[2]) ⊗ Δ[1] :=
    lift (lift (orderSimplexMap ⟨fun i => ⟨min i.1 n, by omega⟩,
        fun i j h => Fin.le_def.2 (min_le_min_right n (Fin.le_def.1 h))⟩)
      (orderSimplexMap ⟨fun i => ⟨i.1 - n, by omega⟩,
        fun i j h => Fin.le_def.2 (Nat.sub_le_sub_right (Fin.le_def.1 h) n)⟩))
      (orderSimplexMap (stepMap _ n))
  refine ⟨ins ≫ G, ?_, ?_⟩
  · let sec : (Δ[n + 1] : SSet.{u}) ⟶ (Δ[n] ⊗ Δ[1]) ⊗ Δ[1] :=
      lift (lift (orderSimplexMap ⟨fun i => ⟨min i.1 n, by omega⟩,
          fun i j h => Fin.le_def.2 (min_le_min_right n (Fin.le_def.1 h))⟩)
        (orderSimplexMap ⟨fun i => ⟨i.1 - n, by omega⟩,
          fun i j h => Fin.le_def.2 (Nat.sub_le_sub_right (Fin.le_def.1 h) n)⟩))
        (orderSimplexMap (stepMap _ n))
    have hsec : sec ≫ collapse = 𝟙 _ := by
      ext d z
      refine SSet.stdSimplex.ext _ _ fun l =>
        (show ∀ a : Fin (n + 2), collapseVertex n ⟨min a.1 n, by omega⟩ ⟨a.1 - n, by omega⟩
          (stepMap (n + 1) n a) = a from fun a => ?_) _
      refine Fin.ext ?_
      have := a.2
      obtain h | h | h : a.1 < n ∨ a.1 = n ∨ a.1 = n + 1 := by omega
      · have hc : stepMap (n + 1) n a = 0 := if_pos h
        rw [collapseVertex, if_pos hc]
        exact min_eq_left h.le
      · have hc : stepMap (n + 1) n a ≠ 0 := by
          rw [show stepMap (n + 1) n a = 1 from if_neg (by omega)]; decide
        rw [collapseVertex, if_neg hc, if_pos (Fin.ext (show a.1 - n = 0 by omega))]
        exact h.symm
      · have hc : stepMap (n + 1) n a ≠ 0 := by
          rw [show stepMap (n + 1) n a = 1 from if_neg (by omega)]; decide
        rw [collapseVertex, if_neg hc, if_neg (fun e => by
          have e' : a.1 - n = 0 := congrArg Fin.val e
          omega)]
        exact h.symm
    have hskip : SSet.stdSimplex.δ (Fin.last (n + 1)).castSucc ≫ ins =
        sec ≫ ((Δ[n] ◁ SSet.stdSimplex.δ 1) ▷ Δ[1]) := by
      have key : ∀ a : Fin (n + 2),
          min ((Fin.last (n + 1)).castSucc.succAbove a).1 n = min a.1 n ∧
          ((Fin.last (n + 1)).castSucc.succAbove a).1 - n =
            ((1 : Fin 3).succAbove ⟨a.1 - n, by omega⟩).1 ∧
          (((Fin.last (n + 1)).castSucc.succAbove a).1 < n ↔ a.1 < n) := fun a => by
        have := a.2
        rw [Fin.succAbove, Fin.succAbove]
        split_ifs <;> simp [Fin.lt_def] at * <;> omega
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
        ext d z <;> refine SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_
      · exact (key _).1
      · exact (key _).2.1
      · exact congrArg Fin.val (if_congr (key _).2.2 rfl rfl)
    rw [reassoc_of% hskip, hG, reassoc_of% hsec]
  · rw [← Category.assoc]
    have : (orderSimplexMap ⟨fun k => ⟨n + k.1, by omega⟩, fun i j h =>
        Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) n)⟩ : (Δ[2] : SSet.{u}) ⟶ Δ[n + 2]) ≫
        ins = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 _) ≫ ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
        ext d z <;> refine SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_
      · exact min_eq_right (Nat.le_add_right _ _)
      · exact Nat.add_sub_cancel_left _ _
      · exact congrArg Fin.val (if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)))
    rw [this, Category.assoc, hG₁, lift_snd_assoc, Category.id_comp]

end InfinityCat
