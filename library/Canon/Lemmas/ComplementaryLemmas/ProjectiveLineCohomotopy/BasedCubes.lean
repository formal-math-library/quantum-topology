import Canon.Lemmas.HomotopyGroup.BasedMapCube
import Canon.Lemmas.Topology.Collapse
import Canon.Lemmas.Topology.CofibredCube

/-!
# Cubes of maps from a collapsed cube

Let `K` be a sphere, a cube of dimension `m` with its boundary collapsed. A cube of dimension
`m + d` in a space `T` is a cube of dimension `d` of based maps `K → T`. If the loops of dimension
`d` in `T` are contractible, every cube of dimension `d` of maps `K → T` is homotopic to a cube of
based maps.

## Main results

* `ComplementaryLemmas.Cohomotopy.exists_homotopic_based`: cubes of maps are homotopic to cubes of based
  maps.
* `ComplementaryLemmas.Cohomotopy.homotopic_const_of_forgetBased`: contractions of based cubes.
* `ComplementaryLemmas.Cohomotopy.exists_based_append`: cubes of based maps from cubes.
-/

open Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.Cohomotopy

variable {K T : Type} [TopologicalSpace K] [TopologicalSpace T] {q : K} {x : T} {d m : ℕ}

/-- A cube of based maps as a cube of maps. -/
def forgetBased (g : Ω^ (Fin d) (ContinuousMap.BasedMap q x) (GenLoop.constBased q x)) :
    Ω^ (Fin d) C(K, T) (.const K x) :=
  ⟨⟨fun u => (g u).1, by fun_prop⟩, fun u hu => congrArg Subtype.val (g.2 u hu)⟩

/-- The base point of a collapsed cube is cofibred. -/
theorem cofibred_point [T2Space K] [Nonempty (Fin m)] {c : Ω^ (Fin m) K q}
    (hc : GenLoop.IsCollapse c) : Cofibred ({q} : Set K) := by
  have h := (cofibred_cubeBoundary m).image_of_isCollapse subset_rfl (q := c)
    ⟨c.1.continuous.isClosedMap.isQuotientMap c.1.continuous hc.surjective, fun u u' =>
      ⟨fun h => (hc.mem_boundary_or_eq u u' h).symm, by
        rintro (rfl | ⟨h, h'⟩)
        exacts [rfl, (c.2 u h).trans (c.2 u' h').symm]⟩⟩
  convert h
  refine subset_antisymm ?_ ?_
  · rintro _ rfl
    exact ⟨fun _ => 0, Cube.zero_mem_boundary, c.2 _ Cube.zero_mem_boundary⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact c.2 u hu

/-- A cube of maps `K → T` is homotopic to a cube of based maps, for a cofibred point of `K`, if all
loops of its dimension in `T` are contractible. -/
theorem exists_homotopic_based [LocallyCompactSpace K] (hq : Cofibred ({q} : Set K))
    (hT : ∀ r : Ω^ (Fin d) T x, GenLoop.Homotopic r GenLoop.const)
    (p : Ω^ (Fin d) C(K, T) (.const K x)) :
    ∃ g : Ω^ (Fin d) (ContinuousMap.BasedMap q x) (GenLoop.constBased q x),
      GenLoop.Homotopic p (forgetBased g) := by
  have hp : Continuous fun z : K × (Fin d → I) => p z.2 z.1 := by fun_prop
  let P : C(K, Ω^ (Fin d) T x) := ⟨fun y => ⟨⟨fun u => p u y, by fun_prop⟩, fun u hu =>
    DFunLike.congr_fun (p.2 u hu) y⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ hp).subtype_mk _⟩
  obtain ⟨H⟩ := hT (P q)
  have hH : Continuous fun z : (({q} : Set K) × I) × (Fin d → I) => H (z.1.2, z.2) := by fun_prop
  let H' : C(({q} : Set K) × I, Ω^ (Fin d) T x) := ⟨fun z => ⟨⟨fun u => H (z.2, u), by fun_prop⟩,
    fun u hu => (H.eq_fst z.2 hu).trans ((P q).2 u hu)⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ hH).subtype_mk _⟩
  obtain ⟨G, hG0, hGq, -⟩ := hq.exists_extension P H' fun a => GenLoop.ext _ _ fun u =>
    (H.apply_zero u).trans (congrArg (p u) a.2.symm)
  obtain ⟨F, hF⟩ : ∃ F : C(I × (Fin d → I), C(K, T)), ∀ s u y, F (s, u) y = G (y, s) u :=
    ⟨ContinuousMap.curry ⟨fun z => G (z.2, z.1.1) z.1.2, by fun_prop⟩, fun _ _ _ => rfl⟩
  have hF₁ (u : Fin d → I) : F (1, u) q = x :=
    (hF 1 u q).trans ((DFunLike.congr_fun (hGq ⟨q, rfl⟩ 1) u).trans (H.apply_one u))
  have hF₂ (s : I) {u : Fin d → I} (hu : u ∈ Cube.boundary (Fin d)) : F (s, u) = .const K x :=
    ContinuousMap.ext fun y => (hF s u y).trans ((G (y, s)).2 u hu)
  exact ⟨⟨⟨fun u => ⟨F (1, u), hF₁ u⟩, by fun_prop⟩, fun u hu => Subtype.ext (hF₂ 1 hu)⟩, ⟨⟨⟨F,
    fun u => ContinuousMap.ext fun y => (hF 0 u y).trans (DFunLike.congr_fun (hG0 y) u),
    fun u => rfl⟩, fun s u hu => (hF₂ s hu).trans (p.2 u hu).symm⟩⟩⟩

/-- A contractible cube of maps `K → T` that are based at a cofibred point of `K` is contractible
among cubes of based maps, if all loops of the next dimension in `T` are contractible. -/
theorem homotopic_const_of_forgetBased [LocallyCompactSpace K] (hq : Cofibred ({q} : Set K))
    (hT : ∀ r : Ω^ (Fin (d + 1)) T x, GenLoop.Homotopic r GenLoop.const)
    {g : Ω^ (Fin d) (ContinuousMap.BasedMap q x) (GenLoop.constBased q x)}
    (hg : GenLoop.Homotopic (forgetBased g) GenLoop.const) : GenLoop.Homotopic g GenLoop.const := by
  obtain ⟨H⟩ := hg
  have hH (w : Fin (d + 1) → I) (y : K) (h : w 0 = 1 ∨ Fin.tail w ∈ Cube.boundary (Fin d)) :
      H (w 0, Fin.tail w) y = x := by
    rcases h with h | h
    · rw [h]
      exact DFunLike.congr_fun (H.apply_one _) y
    · exact (DFunLike.congr_fun (H.eq_fst _ h) y).trans
        (DFunLike.congr_fun ((forgetBased g).2 _ h) y)
  have hH₀ (u : Fin d → I) (y : K) : H (0, u) y = (g u).1 y := DFunLike.congr_fun (H.apply_zero u) y
  have ht : Continuous (Fin.tail : (Fin (d + 1) → I) → Fin d → I) :=
    continuous_pi fun i => continuous_apply i.succ
  -- the values of the contraction at the base point form a loop, which is contractible
  obtain ⟨r, hr⟩ : ∃ r : Ω^ (Fin (d + 1)) T x, ∀ w, r w = H (w 0, Fin.tail w) q :=
    ⟨⟨⟨fun w => H (w 0, Fin.tail w) q, by fun_prop⟩, fun w ⟨i, hi⟩ => by
      induction i using Fin.cases with
      | zero =>
        rcases hi with hi | hi
        · exact (congrArg (fun s => H (s, Fin.tail w) q) hi).trans ((hH₀ _ q).trans (g _).2)
        · exact hH w q (Or.inl hi)
      | succ i => exact hH w q (Or.inr ⟨i, hi⟩)⟩, fun _ => rfl⟩
  obtain ⟨L⟩ := hT r
  have hL (t : I) {w : Fin (d + 1) → I} (hw : w ∈ Cube.boundary (Fin (d + 1))) : L (t, w) = x :=
    (L.eq_fst t hw).trans (r.2 w hw)
  obtain ⟨P, hP⟩ : ∃ P : C(K, C(Fin (d + 1) → I, T)), ∀ y w, P y w = H (w 0, Fin.tail w) y :=
    ⟨ContinuousMap.curry ⟨fun z => H (z.2 0, Fin.tail z.2) z.1, by fun_prop⟩, fun _ _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : C(({q} : Set K) × I, C(Fin (d + 1) → I, T)), ∀ z w, N z w = L (z.2, w) :=
    ⟨ContinuousMap.curry ⟨fun z => L (z.1.2, z.2), by fun_prop⟩, fun _ _ => rfl⟩
  obtain ⟨G, hG₀, hGq, hG⟩ := hq.exists_extension P N fun a => ContinuousMap.ext fun w =>
    (hN _ w).trans ((L.apply_zero w).trans ((hr w).trans ((congrArg (H (w 0, Fin.tail w))
      a.2.symm).trans (hP a w).symm)))
  have hG₁ (y : K) (t : I) (w : Fin (d + 1) → I)
      (h : w 0 = 1 ∨ Fin.tail w ∈ Cube.boundary (Fin d)) : G (y, t) w = x := by
    rcases hG (y, t) with ⟨y', h'⟩ | ⟨a, t', h'⟩
    · rw [h', hP, hH w y' h]
    · rw [h', hN]
      refine hL t' ?_
      rcases h with h | ⟨i, hi⟩
      exacts [⟨0, Or.inr h⟩, ⟨i.succ, hi⟩]
  obtain ⟨M, hM⟩ : ∃ M : C((I × I) × (Fin d → I), C(K, T)), ∀ t s u y,
      M ((t, s), u) y = G (y, t) (Fin.cons s u) :=
    ⟨ContinuousMap.curry ⟨fun z => G (z.2, z.1.1.1) (Fin.cons z.1.1.2 z.1.2), by fun_prop⟩,
      fun _ _ _ _ => rfl⟩
  have hMq (t s : I) (u : Fin d → I) (h : t = 1 ∨ s = 0) : M ((t, s), u) q = x := by
    refine (hM t s u q).trans ((DFunLike.congr_fun (hGq ⟨q, rfl⟩ t) _).trans ((hN _ _).trans ?_))
    rcases h with rfl | rfl
    exacts [L.apply_one _, hL t ⟨0, Or.inl rfl⟩]
  have hMb (t s : I) {u : Fin d → I} (hu : u ∈ Cube.boundary (Fin d)) :
      M ((t, s), u) = .const K x :=
    ContinuousMap.ext fun y => (hM t s u y).trans (hG₁ y t _ (Or.inr hu))
  have hMg (u : Fin d → I) (h : M ((0, 0), u) q = x) :
      (⟨M ((0, 0), u), h⟩ : ContinuousMap.BasedMap q x) = g u :=
    Subtype.ext (ContinuousMap.ext fun y => (hM 0 0 u y).trans (by
      rw [hG₀, hP]
      exact hH₀ u y))
  let g' : Ω^ (Fin d) (ContinuousMap.BasedMap q x) (GenLoop.constBased q x) :=
    ⟨⟨fun u => ⟨M ((1, 0), u), hMq 1 0 u (Or.inl rfl)⟩, by fun_prop⟩,
      fun u hu => Subtype.ext (hMb 1 0 hu)⟩
  refine GenLoop.Homotopic.trans (g := g') ⟨⟨⟨⟨fun z => ⟨M ((z.1, 0), z.2),
    hMq _ _ _ (Or.inr rfl)⟩, by fun_prop⟩, fun u => hMg u _, fun u => rfl⟩, fun t u hu =>
    (Subtype.ext (hMb t 0 hu)).trans (g.2 u hu).symm⟩⟩
    ⟨⟨⟨⟨fun z => ⟨M ((1, z.1), z.2), hMq _ _ _ (Or.inl rfl)⟩, by fun_prop⟩, fun u => rfl,
      fun u => Subtype.ext (ContinuousMap.ext fun y => (hM 1 1 u y).trans
        (hG₁ y 1 _ (Or.inl rfl)))⟩, fun s u hu => Subtype.ext ((hMb 1 s hu).trans
          (hMb 1 0 hu).symm)⟩⟩

/-- A cube of `T` as a cube of based maps from a collapsed cube. -/
theorem exists_based_append [T2Space K] {c : Ω^ (Fin m) K q} (hc : GenLoop.IsCollapse c)
    [Nonempty (Fin m)] (r : Ω^ (Fin (m + d)) T x) :
    ∃ g : Ω^ (Fin d) (ContinuousMap.BasedMap q x) (GenLoop.constBased q x),
      ∀ u v, (g u).1 (c v) = r (Fin.append v u) := by
  have hr : ∀ v u, v ∈ Cube.boundary (Fin m) ∨ u ∈ Cube.boundary (Fin d) →
      r (Fin.append v u) = x := by
    rintro v u (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact r.2 _ ⟨Fin.castAdd d i, by simpa using hi⟩
    · exact r.2 _ ⟨Fin.natAdd m i, by simpa using hi⟩
  obtain ⟨G, hG⟩ := hc.exists_eq_comp (Z := Fin d → I) (x := x)
    ⟨fun z => r (Fin.append z.2 z.1), r.1.continuous.comp
      ((Fin.continuous_append m d).comp (continuous_snd.prodMk continuous_fst))⟩
    fun u v hv => hr v u (Or.inl hv)
  have hG₀ (u : Fin d → I) : G.curry u q = x := by
    rw [← c.2 (fun _ => 0) Cube.zero_mem_boundary]
    exact (hG u _).trans (hr _ u (Or.inl Cube.zero_mem_boundary))
  refine ⟨⟨⟨fun u => ⟨G.curry u, hG₀ u⟩, G.curry.continuous.subtype_mk _⟩, fun u hu =>
    Subtype.ext (ContinuousMap.ext fun y => ?_)⟩, hG⟩
  obtain ⟨v, rfl⟩ := hc.surjective y
  exact (hG u v).trans (hr v u (Or.inr hu))

/-- A collapse of a cube of `T` is also a collapse when its first coordinates belong to a collapsed
cube. -/
theorem isCollapse_evalAlong [LocallyCompactSpace K] {c : Ω^ (Fin m) K q}
    {r : Ω^ (Fin (m + d)) T x} (hr : GenLoop.IsCollapse r)
    {g : Ω^ (Fin d) (ContinuousMap.BasedMap q x) (GenLoop.constBased q x)}
    (hg : ∀ u v, (g u).1 (c v) = r (Fin.append v u)) :
    GenLoop.IsCollapse (GenLoop.evalAlong c g) := by
  have hb (w : Fin (d + m) → I) (h : Fin.append (fun j => w (Fin.natAdd d j))
      (fun i => w (Fin.castAdd m i)) ∈ Cube.boundary (Fin (m + d))) :
      w ∈ Cube.boundary (Fin (d + m)) := by
    obtain ⟨i, hi⟩ := h
    induction i using Fin.addCases with
    | left i => exact ⟨Fin.natAdd d i, by simpa using hi⟩
    | right i => exact ⟨Fin.castAdd m i, by simpa using hi⟩
  refine ⟨fun z => ?_, fun w w' h => ?_⟩
  · obtain ⟨t, rfl⟩ := hr.surjective z
    refine ⟨Fin.append (fun i => t (Fin.natAdd m i)) (fun j => t (Fin.castAdd d j)), ?_⟩
    refine (GenLoop.evalAlong_append c g _ _).trans ((hg _ _).trans (congrArg r ?_))
    exact Fin.append_castAdd_natAdd
  · refine (hr.mem_boundary_or_eq _ _ (((hg _ _).symm.trans h).trans (hg _ _))).imp
      (fun h => ⟨hb w h.1, hb w' h.2⟩) fun h => funext fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa using congrFun h (Fin.natAdd m i)
    | right i => simpa using congrFun h (Fin.castAdd d i)

end ComplementaryLemmas.Cohomotopy
