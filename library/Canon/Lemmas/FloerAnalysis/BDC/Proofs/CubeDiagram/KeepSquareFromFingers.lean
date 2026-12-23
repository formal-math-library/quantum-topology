import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareNice
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquarePolygons

/-!
# Kept squares without polygons at the start

The nice diagram in which given squares become stacks is reached from a system whose regions need
not be discs: fingers first make polygons of them, around the squares and the squares next to
them.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_keepSquares_of_fingers`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

theorem SquareMap.IsStack.mono {M : SquareMap} {O O' : Set M.Dart} (hO : O' ⊆ O) {x z : M.Dart}
    (h : M.IsStack O x z) : M.IsStack O' x z := by
  induction h with
  | single h₁ h₂ => exact .single h₁ h₂
  | cons h₁ h₂ h₃ h₄ _ ih => exact .cons h₁ h₂ (fun h => h₃ (hO h)) (fun h => h₄ (hO h)) ih

namespace CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o} {F' : H'.CurveFrame o}
  {K : Set H.Dart} {O : H.Dart → H'.Dart}

/-- The faces of the map of a frame are the faces of the frame. -/
theorem sameFace_toSquareMap_iff_sameFace {x y : H.Dart} :
    F.toSquareMap.SameFace x y ↔ F.SameFace x y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | refl => exact Relation.EqvGen.refl x
    | tail _ hs ih =>
      rcases hs with rfl | rfl
      exacts [ih.trans (sameFace_edgeStep true _), ih.trans (sameFace_edgeStep false _)]
  · refine (h.mem_iff (T := {z | F.toSquareMap.SameFace x z}) fun a z hz => ?_).1
      Relation.ReflTransGen.refl
    cases a
    exacts [hz.tail (Or.inr rfl), hz.tail (Or.inl rfl)]

theorem KeepsFaces.reach (h : F.KeepsFaces F' K O) {j : ℕ} {y : F.toSquareMap.Dart}
    (hy : F.toSquareMap.Reach j y) : F'.toSquareMap.Reach j (O y) := by
  induction hy with
  | marked hm => exact .marked ((h.marked_iff _).2 hm)
  | face _ hs ih =>
    exact ih.of_sameFace (sameFace_toSquareMap_iff_sameFace.2
      (h.sameFace _ _ (sameFace_toSquareMap_iff_sameFace.1 (Relation.ReflTransGen.single hs))))
  | @cross j y _ ih =>
    show F'.toSquareMap.Reach (j + 1) (O (H.flipDart false y))
    rw [h.samePlaces.flipDart]
    exact ih.cross

/-- A kept face has as many corners as before. -/
theorem KeepsFaces.half_eq (h : F.KeepsFaces F' K O) (hK : ∀ b, ∀ y ∈ K, F.edgeStep b y ∈ K)
    {x : H.Dart} (hx : x ∈ K) : F'.toSquareMap.half (O x) = F.toSquareMap.half x := by
  have key : ∀ n, F'.toSquareMap.rot^[n] (O x) = O (F.toSquareMap.rot^[n] x) ∧
      F.toSquareMap.rot^[n] x ∈ K := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hx⟩
    | succ n ih =>
      obtain ⟨he, hK'⟩ := ih
      rw [iterate_succ_apply', iterate_succ_apply', he]
      refine ⟨?_, hK false _ (hK true _ hK')⟩
      show F'.edgeStep false (F'.edgeStep true _) = _
      rw [h.edgeStep_eq true _ hK', h.edgeStep_eq false _ (hK true _ hK')]
      rfl
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  show F'.toSquareMap.rot^[n] (O x) = O x ↔ F.toSquareMap.rot^[n] x = x
  rw [(key n).1]
  exact h.injective.eq_iff

end CurveSystem.CurveFrame

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

variable (H : PointedHeegaardDiagram) {l : ℕ} (z : Fin l → H.surface)

/-- In a class of systems of a diagram closed under fingers in charts and slides at sites, a
system with all circles crossed, given squares between marked regions and a set `K` of faces
containing them which fingers can go around leads to a nice system in which each square is a
stack of squares. Beyond an alpha edge of a square there is a face within one beta edge of the
marked ones, or a bigon or square in `K` whose neighbours are as near, those across beta edges
one step farther. -/
theorem exists_isNice_keepSquares_of_fingers
    (Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop)
    (hgood : ∀ c, Good c → (∀ i, z i ∈ c.complement) ∧ ∃ H', H.IsCurveChange c H')
    (hmove : ∀ c, Good c → ∀ χ : (c.addBases z).FingerChart H.orientation,
      ∃ d, Good d ∧ χ.IsFingered (d.addBases z))
    (hsite : ∀ c, Good c → ∀ site : (c.addBases z).SlideSite H.orientation,
      ∃ d, Good d ∧ d.addBases z = site.slidSystem)
    (hm : 0 < H.genus + H.numBasepoints - 1)
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints} (hc : Good c)
    (F : (c.addBases z).CurveFrame H.orientation) (hne : ∀ b i, (F.times b i).Nonempty)
    {K : Set (c.addBases z).Dart} (hK : ∀ b, ∀ y ∈ K, F.edgeStep b y ∈ K)
    (hsplit : F.CanFingerAround K) {ι : Type} (x : ι → (c.addBases z).Dart)
    (hxK : ∀ i, x i ∈ K) (hx : ∀ i, ¬ F.toSquareMap.marked (x i) ∧ F.toSquareMap.half (x i) = 2)
    (hrung : ∀ i, F.toSquareMap.marked (F.toSquareMap.fB (x i)) ∧
      F.toSquareMap.marked (F.toSquareMap.fB (F.toSquareMap.sA (x i))))
    (hnear : ∀ i y, F.toSquareMap.SameFace (x i) y →
      (∃ j ≤ 1, F.toSquareMap.Reach j (F.toSquareMap.fA y)) ∨
        F.toSquareMap.fA y ∈ K ∧ F.toSquareMap.half (F.toSquareMap.fA y) ≤ 2 ∧
          ∀ w, F.toSquareMap.SameFace (F.toSquareMap.fA y) w →
            (∃ j ≤ 1, F.toSquareMap.Reach j (F.toSquareMap.fA w)) ∧
              ∃ j ≤ 2, F.toSquareMap.Reach j (F.toSquareMap.fB w))
    (hcirc : ∀ i y, y = x i ∨ y = F.edgeStep true (x i) → y.1 ≠ (F.edgeStep false y).1 ∧
      (F.edgeStep false ((c.addBases z).flipDart true y)).1 ≠ (F.edgeStep false y).1) :
    ∃ c', Good c' ∧ (c'.addBases z).IsNice H.orientation ∧
      (c'.addBases z).HasPolygonRegions H.orientation ∧
      ∃ (F' : (c'.addBases z).CurveFrame H.orientation)
        (O : (c.addBases z).Dart → (c'.addBases z).Dart),
        F.SamePlaces F' O ∧
        (∀ y y', F'.edgeStep false (O y) = O y' → F.edgeStep false y = y') ∧
        c'.alpha = c.alpha ∧
        (∀ i y, y = x i ∨ y = F.edgeStep true (x i) → ∀ p ∈ F.edgeArc false y,
          ∀ᶠ q in 𝓝 p, q ∈ c'.betaUnion ↔ q ∈ c.betaUnion) ∧ ∀ i,
          F'.toSquareMap.IsStack (range O) (O (x i)) (O (F.toSquareMap.sA (x i))) ∧
          F'.toSquareMap.sB (O (x i)) = O (F.toSquareMap.sB (x i)) ∧
          F'.toSquareMap.sB (O (F.toSquareMap.sA (x i))) =
            O (F.toSquareMap.sB (F.toSquareMap.sA (x i))) ∧
          F'.toSquareMap.marked (F'.toSquareMap.fB (O (x i))) ∧
          F'.toSquareMap.marked (F'.toSquareMap.fB (O (F.toSquareMap.sA (x i)))) := by
  obtain ⟨d, hd, hpoly, G, O, hO⟩ :=
    H.exists_hasPolygonRegions_keepsFaces z Good hgood hmove hm hc F hne hK hsplit
  have hxK' : ∀ {i y}, y = x i ∨ y = F.edgeStep true (x i) → y ∈ K := fun {i y} hy => by
    rcases hy with rfl | rfl
    exacts [hxK i, hK true _ (hxK i)]
  have hfA : ∀ y, G.toSquareMap.fA (O y) = O (F.toSquareMap.fA y) := fun y =>
    (hO.samePlaces.flipDart true y).symm
  have hfB : ∀ y, G.toSquareMap.fB (O y) = O (F.toSquareMap.fB y) := fun y =>
    (hO.samePlaces.flipDart false y).symm
  have hsA : ∀ i, G.edgeStep true (O (x i)) = O (F.edgeStep true (x i)) := fun i =>
    hO.edgeStep_eq true _ (hxK i)
  have hdist : ∀ {n y}, (∃ j ≤ n, F.toSquareMap.Reach j y) → G.toSquareMap.dist (O y) ≤ n :=
    fun ⟨j, hj, hr⟩ => le_trans (Nat.sInf_le (hO.reach hr)) hj
  obtain ⟨c', hc', hnice, hpoly', F', O', hsame, hsB, hα, hnr, hst⟩ :=
    H.exists_isNice_keepSquares z Good hgood hmove hsite hd hpoly G (fun i => O (x i))
      (fun i => ⟨fun hm => (hx i).1 ((hO.marked_iff _).1 hm),
        (hO.half_eq hK (hxK i)).trans (hx i).2⟩)
      (fun i => ⟨by rw [hfB]; exact (hO.marked_iff _).2 (hrung i).1, by
        show G.toSquareMap.marked (G.toSquareMap.fB (G.edgeStep true (O (x i))))
        rw [hsA, hfB]
        exact (hO.marked_iff _).2 (hrung i).2⟩)
      (fun i y' hy' => by
        obtain ⟨y, -, hxy, rfl⟩ :=
          hO.exists_of_sameFace hK (hxK i) (CurveFrame.sameFace_toSquareMap_iff_sameFace.1 hy')
        rw [hfA]
        rcases hnear i y (CurveFrame.sameFace_toSquareMap_iff_sameFace.2 hxy) with
          h | ⟨hyK, hh, hW⟩
        · exact Or.inl (hdist h)
        · refine Or.inr ⟨(hO.half_eq hK hyK).trans_le hh, fun w' hw' => ?_⟩
          obtain ⟨w, -, hyw, rfl⟩ :=
            hO.exists_of_sameFace hK hyK (CurveFrame.sameFace_toSquareMap_iff_sameFace.1 hw')
          obtain ⟨h₁, h₂⟩ := hW w (CurveFrame.sameFace_toSquareMap_iff_sameFace.2 hyw)
          rw [hfA, hfB]
          exact ⟨hdist h₁, Or.inr (hdist h₂)⟩)
      (fun i y' hy' => by
        obtain ⟨y, hy, rfl⟩ : ∃ y, (y = x i ∨ y = F.edgeStep true (x i)) ∧ y' = O y := by
          rcases hy' with rfl | rfl
          exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, hsA i⟩]
        exact hO.rung (hxK' hy) (hcirc i y hy).1 (hcirc i y hy).2)
  refine ⟨c', hc', hnice, hpoly', F', O' ∘ O, hO.samePlaces.comp hsame,
    fun y y' he => hO.eq_of_edgeStep y y' (hsB _ _ he),
    hα.trans hO.alpha_eq, fun i y hy p hp => ?_, fun i => ?_⟩
  · obtain ⟨hp', hn⟩ := hO.edgeArc y (hxK' hy) (hcirc i y hy).1 (hcirc i y hy).2 p hp
    have hn' := hnr i (O y) (hy.imp (congrArg O) fun h => (congrArg O h).trans (hsA i).symm) p hp'
    exact (hn'.and hn).mono fun q hq => hq.1.trans hq.2
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hst i
    have eA : G.toSquareMap.sA (O (x i)) = O (F.toSquareMap.sA (x i)) := hsA i
    have eB : G.toSquareMap.sB (O (x i)) = O (F.toSquareMap.sB (x i)) :=
      hO.edgeStep_eq false _ (hxK i)
    have eBA : G.toSquareMap.sB (O (F.toSquareMap.sA (x i))) =
        O (F.toSquareMap.sB (F.toSquareMap.sA (x i))) :=
      hO.edgeStep_eq false _ (hxK' (Or.inr rfl))
    rw [eA] at h₁ h₃ h₅
    rw [eB] at h₂
    rw [eBA] at h₃
    exact ⟨h₁.mono (range_comp_subset_range O O'), h₂, h₃, h₄, h₅⟩

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
