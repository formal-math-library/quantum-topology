import Canon.Bridge.Proofs.CraneYetter.Moves.Independence

/-!
# Transport of the sum along bijections of the faces

A bijection of the increasing faces of two families of 4-simplices, with permutations of the
labels that keep the dimensions, carries one sum to the other once it does so for every simplex.
An order-preserving map of the vertices is the first case.

## Main results

* `CraneYetter.Bridge.facetSumWith_transport`: transport.
* `CraneYetter.Bridge.facetSum_image_strictMonoOn`: order-preserving maps of the vertices.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t t' i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {M : ℕ} {V : Type t} {W : Type t'}

/-- The factor of the image of a simplex. -/
theorem term_comp (pos : Bool) (E : (Fin 4 → V) → FrameFamily k J M) (f : (Fin 3 → V) → ι)
    (j : (Fin 4 → V) → Fin M) (g : W → V) (s : Fin 5 → W) :
    term pos E f j (g ∘ s) =
      term pos (fun q => E (g ∘ q)) (fun q => f (g ∘ q)) (fun q => j (g ∘ q)) s := by
  simp only [term, comp_vec₃, Function.comp_apply, Function.comp_assoc]

variable [Fintype ι] [Nonempty ι] [NeZero M] [LinearOrder V] [LinearOrder W]
  {P : Finset (Fin 5 → V)} {Q : Finset (Fin 5 → W)} {E : (Fin 4 → V) → FrameFamily k J M}
  {E' : (Fin 4 → W) → FrameFamily k J M}

/-- Two sums agree when a bijection of the faces, with permutations of the labels that keep the
dimensions, matches the factors. -/
theorem facetSumWith_transport (ψ : ∀ m, (Fin m → W) → Fin m → V) (d : (Fin 3 → W) → ι ≃ ι)
    (hψ : ∀ m, Set.BijOn (ψ m) (Facets.faces Q m) (Facets.faces P m))
    (hd : ∀ q a, qdim k (J (d q a)) = qdim k (J a))
    (hterm : ∀ (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M) (f' : (Fin 3 → W) → ι)
      (j' : (Fin 4 → W) → Fin M), (∀ q ∈ Facets.faces Q 3, f (ψ 3 q) = d q (f' q)) →
      (∀ q ∈ Facets.faces Q 4, j (ψ 4 q) = j' q) → ∀ s ∈ Facets.faces Q 5,
        term (decide (ψ 5 s ∈ P)) E f j (ψ 5 s) = term (decide (s ∈ Q)) E' f' j' s) :
    facetSumWith E P = facetSumWith E' Q := by
  classical
  have hcard : ∀ m, (Facets.faces P m).card = (Facets.faces Q m).card := fun m =>
    (Finset.card_bij (fun q _ => ψ m q) (fun q hq => (hψ m).mapsTo hq)
      (fun q hq q' hq' h => (hψ m).injOn hq hq' h) fun p hp => by
        obtain ⟨q, hq, h⟩ := (hψ m).surjOn hp
        exact ⟨q, hq, h⟩).symm
  have hmem : ∀ {m} (q : Facets.faces Q m), ψ m q ∈ Facets.faces P m := fun q =>
    (hψ _).mapsTo q.2
  let e : ∀ m, Facets.faces Q m ≃ Facets.faces P m := fun m => (hψ m).equiv _
  have he : ∀ {m} (q : Facets.faces Q m), ((e m q : Facets.faces P m) : Fin m → V) = ψ m q :=
    fun _ => rfl
  unfold facetSumWith
  rw [hcard 1, hcard 2]
  congr 1
  symm
  refine sumOn_reindex (e 3) (fun q => d q) fun x => ?_
  set f := Function.updateFinset (fun _ => Classical.arbitrary ι) (Facets.faces P 3)
    fun a => d ((e 3).symm a) (x ((e 3).symm a)) with hf
  set f' := Function.updateFinset (fun _ => Classical.arbitrary ι) (Facets.faces Q 3) x with hf'
  have hfq : ∀ q : Facets.faces Q 3, f (ψ 3 q) = d q (f' q) := fun q => by
    simp [hf, hf', Function.updateFinset, ← he]
  refine congr_arg₂ (· * ·) ?_ ?_
  · rw [← Finset.prod_coe_sort (Facets.faces P 3), ← (e 3).prod_comp, ← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun q _ => by rw [he, hfq, hd]
  refine sumOn_reindex (e 4) (fun _ => Equiv.refl _) fun y => ?_
  set j := Function.updateFinset (fun _ => (0 : Fin M)) (Facets.faces P 4)
    fun a => Equiv.refl (Fin M) (y ((e 4).symm a)) with hj
  set j' := Function.updateFinset (fun _ => (0 : Fin M)) (Facets.faces Q 4) y with hj'
  have hjq : ∀ q : Facets.faces Q 4, j (ψ 4 q) = j' q := fun q => by
    simp [hj, hj', Function.updateFinset, ← he]
  rw [← Finset.prod_coe_sort (Facets.faces P 5), ← (e 5).prod_comp, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun s _ => (hterm f j f' j' (fun q hq => hfq ⟨q, hq⟩)
    (fun q hq => hjq ⟨q, hq⟩) s s.2).symm

omit [Fintype ι] [Nonempty ι] [LinearOrder V] [LinearOrder W] in
/-- The vertices of a face. -/
theorem mem_verts_of_mem_faces [LinearOrder V] {m : ℕ} {q : Fin m → V}
    (hq : q ∈ Facets.faces P m) (a : Fin m) : q a ∈ Facets.verts P := by
  obtain ⟨-, s, hs, u, rfl⟩ := Facets.mem_faces.1 hq
  exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

omit [LinearOrder V] [LinearOrder W] in
/-- An image of a closed family under a map injective on its vertices is closed. -/
theorem isClosed_image [DecidableEq V] [DecidableEq W] (hP : Facets.IsClosed P) {g : V → W}
    (hg : Set.InjOn g (Facets.verts P)) : Facets.IsClosed (P.image (g ∘ ·)) := by
  have hv : ∀ t ∈ P, ∀ a, t a ∈ (Facets.verts P : Set V) := fun t ht a =>
    Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hi : ∀ t ∈ P, ∀ t' : Fin 5 → V, (∀ a, t' a ∈ (Facets.verts P : Set V)) →
      g ∘ t = g ∘ t' → t = t' := fun t ht t' ht' h =>
    funext fun a => hg (hv t ht a) (ht' a) (congrFun h a)
  refine ⟨fun _ ht₀ => ?_, fun _ ht₀ e he => ?_, fun _ ht₀ e he h => ?_, fun _ ht₀ => ?_⟩
  all_goals obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht₀
  · exact fun a b h => hP.injective t ht (hg (hv t ht a) (hv t ht b) h)
  · exact Finset.mem_image.2 ⟨t ∘ e, hP.comp_mem t ht e he, rfl⟩
  · obtain ⟨t', ht', h'⟩ := Finset.mem_image.1 h
    exact hP.comp_notMem t ht e he (hi t' ht' (t ∘ e) (fun a => hv t ht _) h' ▸ ht')
  · obtain ⟨v, hvP, huniq⟩ := hP.existsUnique_opposite t ht
    have hcons : ∀ (w : V) (p : Fin 4 → V),
        g ∘ (Fin.cons w p : Fin 5 → V) = Fin.cons (g w) (g ∘ p) := fun w p => by
      funext a; refine Fin.cases ?_ (fun a => ?_) a <;> rfl
    refine ⟨g v, Finset.mem_image.2 ⟨_, hvP, hcons _ _⟩, fun w hw => ?_⟩
    obtain ⟨t', ht', h'⟩ := Finset.mem_image.1 hw
    have htail : t' = Fin.cons (t' 0) (Fin.tail t ∘ Equiv.swap 0 1) := by
      refine hi t' ht' _ (Fin.cases (hv t' ht' 0) fun a => hv t ht _) ?_
      rw [hcons, h']
      funext a
      refine Fin.cases ?_ (fun a => ?_) a
      · simp [← congrFun h' 0]
      · rfl
    have : t' 0 = v := huniq _ (htail ▸ ht')
    exact (congrFun h' 0).symm.trans (congrArg g this)

/-- An order-preserving map of the vertices does not change the sum. -/
theorem facetSum_image_strictMonoOn {g : V → W}
    (hg : StrictMonoOn g (Facets.verts P)) :
    facetSum k J (P.image (g ∘ ·)) = facetSum k J P := by
  classical
  set Q := P.image (g ∘ ·) with hQdef
  have hmem : ∀ {m} {p : Fin m → V}, p ∈ Facets.faces P m →
      g ∘ p ∈ Facets.faces Q m := fun {m p} hp => by
    have hm := fun a b (h : a < b) => hg (mem_verts_of_mem_faces hp a)
      (mem_verts_of_mem_faces hp b) (Facets.strictMono_of_mem_faces hp h)
    obtain ⟨-, s, hs, u, rfl⟩ := Facets.mem_faces.1 hp
    exact Facets.mem_faces.2 ⟨hm, g ∘ s, Finset.mem_image_of_mem _ hs, u, rfl⟩
  have hbij : ∀ m, Set.BijOn (fun p : Fin m → V => g ∘ p) (Facets.faces P m)
      (Facets.faces Q m) := fun m => by
    refine ⟨fun p hp => hmem hp, fun p hp p' hp' h => funext fun a => ?_, fun q hq => ?_⟩
    · exact hg.injOn (mem_verts_of_mem_faces hp a) (mem_verts_of_mem_faces hp' a) (congrFun h a)
    · obtain ⟨hqm, s, hs, u, rfl⟩ := Facets.mem_faces.1 hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      have hv : ∀ a, (t ∘ u) a ∈ Facets.verts P := fun a =>
        Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact ⟨t ∘ u, Facets.mem_faces.2 ⟨fun a b h => (hg.lt_iff_lt (hv a) (hv b)).1 (hqm h),
        t, ht, u, rfl⟩, rfl⟩
  refine facetSumWith_transport (fun _ p => g ∘ p) (fun _ => Equiv.refl ι) hbij (fun _ _ => rfl)
    fun f j f' j' hf hj s hs => ?_
  have hiff : g ∘ s ∈ Q ↔ s ∈ P := by
    refine ⟨fun h => ?_, fun h => Finset.mem_image_of_mem _ h⟩
    obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
    have : t = s := funext fun a => hg.injOn
      (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      (mem_verts_of_mem_faces hs a) (congrFun h a)
    exact this ▸ ht
  simp only [hiff, term_comp]
  exact term_congr (fun u hu => hf _ (Facets.comp_mem_faces hs hu))
    fun l => ⟨rfl, hj _ (Facets.comp_mem_faces hs (Fin.strictMono_succAbove l))⟩

end CraneYetter.Bridge
