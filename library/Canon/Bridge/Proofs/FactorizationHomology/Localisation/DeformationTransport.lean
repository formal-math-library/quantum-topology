/-
Gluing functors on subspaces along deformations into the subspaces.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.CommSq

/-!
# Local systems glued along deformations

Let `U i` be subspaces of a space `X`, not necessarily open, and let deformations of `X` be
given that keep every `U i` and move every compact family of points into one of them.  Functors on
the fundamental groupoids of the `U i`, compared on the intersections, then extend to a functor on
the classes of paths in `X` between the points of the `U i`.

## Main definitions and results

* `FactorizationHomology.Bridge.DeformationCover`: the deformations.
* `FactorizationHomology.Bridge.LocalSystems`: the functors on the `U i` and their comparisons.
* `LocalSystems.functor`: the glued functor; `functor_map_of_mem`, `functor_map_switch`: it
  extends the local functors and their comparisons.
* `DeformationCover.naturality_of_local`: naturality is seen inside the `U i`.
-/

open CategoryTheory unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe v u w

variable {X : Type*} [TopologicalSpace X] {ι : Type w} {U : ι → Set X}

/-- The paths around a continuous square have homotopic composites. -/
theorem quotient_square {Y : Type*} [TopologicalSpace Y] (G : C(I × I, Y)) {a b c d : Y}
    (p : Path a b) (q : Path b d) (r : Path a c) (s : Path c d) (hp : ∀ t, G (t, 0) = p t)
    (hq : ∀ t, G (1, t) = q t) (hr : ∀ t, G (0, t) = r t) (hs : ∀ t, G (t, 1) = s t) :
    (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q) =
      (Path.Homotopic.Quotient.mk r).trans (Path.Homotopic.Quotient.mk s) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_refl 0, zero_le_one⟩
  obtain rfl : a = G (0, 0) := p.source.symm.trans (hp 0).symm
  obtain rfl : b = G (1, 0) := p.target.symm.trans (hp 1).symm
  obtain rfl : c = G (0, 1) := s.source.symm.trans (hs 0).symm
  obtain rfl : d = G (1, 1) := s.target.symm.trans (hs 1).symm
  let bot : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  obtain rfl : p = bot.map G.continuous := Path.ext (funext fun t => (hp t).symm)
  obtain rfl : q = right.map G.continuous := Path.ext (funext fun t => (hq t).symm)
  obtain rfl : r = left.map G.continuous := Path.ext (funext fun t => (hr t).symm)
  obtain rfl : s = top.map G.continuous := Path.ext (funext fun t => (hs t).symm)
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans,
    ← Path.map_trans]
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic _ _).map G)

/-- Deformations of a space that keep the subspaces of a family and move every compact family of
points into one of them. -/
structure DeformationCover (U : ι → Set X) where
  /-- The names of the deformations. -/
  Idx : Type*
  /-- The deformations. -/
  deform : Idx → C(I × X, X)
  deform_zero : ∀ μ x, deform μ (0, x) = x
  mem : ∀ μ t i x, x ∈ U i → deform μ (t, x) ∈ U i
  exists_deform : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (g : C(T, X)),
    ∃ μ i, ∀ t, deform μ (1, g t) ∈ U i

/-- A point of a member of the family. -/
structure CoverPoint (U : ι → Set X) where
  /-- The member. -/
  idx : ι
  /-- The point. -/
  pt : X
  mem : pt ∈ U idx

/-- The classes of paths in the space between the points of the members. -/
abbrev CoverPoints (U : ι → Set X) : Type _ :=
  InducedCategory (FundamentalGroupoid X) fun p : CoverPoint U => (⟨p.pt⟩ : FundamentalGroupoid X)

/-- The morphism of a path. -/
abbrev CoverPoints.pathHom {p q : CoverPoints U} (γ : Path p.pt q.pt) : p ⟶ q :=
  InducedCategory.homMk (Path.Homotopic.Quotient.mk γ)

/-- A path inside a subspace as a path of the subspace. -/
def pathInside {s : Set X} {x y : X} (p : Path x y) (hx : x ∈ s) (hy : y ∈ s)
    (h : ∀ t, p t ∈ s) : Path (⟨x, hx⟩ : s) ⟨y, hy⟩ where
  toFun t := ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk h
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

namespace DeformationCover

variable (D : DeformationCover U)

/-- The last map of a deformation. -/
def stop (μ : D.Idx) : C(X, X) :=
  ⟨fun x => D.deform μ (1, x), by fun_prop⟩

/-- The track of a point under a deformation. -/
def track (μ : D.Idx) (x : X) : Path x (D.stop μ x) where
  toFun t := D.deform μ (t, x)
  continuous_toFun := by fun_prop
  source' := D.deform_zero μ x
  target' := rfl

theorem stop_apply (μ : D.Idx) (x : X) : D.stop μ x = D.deform μ (1, x) :=
  rfl

theorem stop_mem (μ : D.Idx) {i : ι} {x : X} (h : x ∈ U i) : D.stop μ x ∈ U i :=
  D.mem μ 1 i x h

theorem track_mem (μ : D.Idx) (t : I) {i : ι} {x : X} (h : x ∈ U i) : D.track μ x t ∈ U i :=
  D.mem μ t i x h

/-- The square swept out by a path under a deformation. -/
def sweep (μ : D.Idx) {x y : X} (γ : Path x y) : C(I × I, X) :=
  (D.deform μ).comp ⟨fun z => (z.2, γ z.1), by fun_prop⟩

theorem sweep_zero_right (μ : D.Idx) {x y : X} (γ : Path x y) (t : I) :
    D.sweep μ γ (t, 0) = γ t :=
  D.deform_zero μ _

theorem sweep_one_left (μ : D.Idx) {x y : X} (γ : Path x y) (t : I) :
    D.sweep μ γ (1, t) = D.track μ y t :=
  congrArg (fun z => D.deform μ (t, z)) γ.target

theorem sweep_zero_left (μ : D.Idx) {x y : X} (γ : Path x y) (t : I) :
    D.sweep μ γ (0, t) = D.track μ x t :=
  congrArg (fun z => D.deform μ (t, z)) γ.source

/-- A path is seen after a deformation, between the tracks of its ends. -/
theorem mk_eq_track_trans (μ : D.Idx) {x y : X} (γ : Path x y) :
    Path.Homotopic.Quotient.mk γ =
      (Path.Homotopic.Quotient.mk (D.track μ x)).trans
        ((Path.Homotopic.Quotient.mk (γ.map (D.stop μ).continuous)).trans
          (Path.Homotopic.Quotient.mk (D.track μ y)).symm) := by
  have h := quotient_square (D.sweep μ γ) γ (D.track μ y) (D.track μ x)
    (γ.map (D.stop μ).continuous) (D.sweep_zero_right μ γ) (D.sweep_one_left μ γ)
    (D.sweep_zero_left μ γ) fun _ => rfl
  rw [← Path.Homotopic.Quotient.trans_assoc, ← h, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

end DeformationCover

variable (C : Type u) [Category.{v} C] in
/-- Functors on the fundamental groupoids of the members of a family of subspaces, compared on
their intersections. -/
structure LocalSystems (U : ι → Set X) where
  /-- The functor of a member. -/
  sys : ∀ i, FundamentalGroupoid (U i) ⥤ C
  /-- The comparison at a common point. -/
  compare : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
    (sys i).obj ⟨⟨x, hi⟩⟩ ⟶ (sys j).obj ⟨⟨x, hj⟩⟩
  compare_self : ∀ i x (h : x ∈ U i), compare i i x h h = 𝟙 _
  compare_comp : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    compare i j x hi hj ≫ compare j k x hj hk = compare i k x hi hk
  compare_natural : ∀ i j {x y : X} (p : Path x y) (hxi : x ∈ U i) (hyi : y ∈ U i)
    (hpi : ∀ t, p t ∈ U i) (hxj : x ∈ U j) (hyj : y ∈ U j) (hpj : ∀ t, p t ∈ U j),
    (sys i).map (X := ⟨⟨x, hxi⟩⟩) (Y := ⟨⟨y, hyi⟩⟩)
        (Path.Homotopic.Quotient.mk (pathInside p hxi hyi hpi)) ≫ compare i j y hyi hyj =
      compare i j x hxi hxj ≫ (sys j).map (X := ⟨⟨x, hxj⟩⟩) (Y := ⟨⟨y, hyj⟩⟩)
        (Path.Homotopic.Quotient.mk (pathInside p hxj hyj hpj))

namespace LocalSystems

variable {C : Type u} [Category.{v} C] (L : LocalSystems C U)

/-- The transport along a path inside a member. -/
def move (i : ι) {x y : X} (p : Path x y) (hx : x ∈ U i) (hy : y ∈ U i) (h : ∀ t, p t ∈ U i) :
    (L.sys i).obj ⟨⟨x, hx⟩⟩ ⟶ (L.sys i).obj ⟨⟨y, hy⟩⟩ :=
  (L.sys i).map (Path.Homotopic.Quotient.mk (pathInside p hx hy h))

@[reassoc]
theorem move_comm (i j : ι) {x y : X} (p : Path x y) (hxi : x ∈ U i) (hyi : y ∈ U i)
    (hpi : ∀ t, p t ∈ U i) (hxj : x ∈ U j) (hyj : y ∈ U j) (hpj : ∀ t, p t ∈ U j) :
    L.move i p hxi hyi hpi ≫ L.compare i j y hyi hyj =
      L.compare i j x hxi hxj ≫ L.move j p hxj hyj hpj :=
  L.compare_natural i j p hxi hyi hpi hxj hyj hpj

@[reassoc]
theorem compare_comp' (i j k : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    L.compare i j x hi hj ≫ L.compare j k x hj hk = L.compare i k x hi hk :=
  L.compare_comp i j k x hi hj hk

theorem move_refl (i : ι) {x : X} (hx : x ∈ U i) :
    L.move i (Path.refl x) hx hx (fun _ => hx) = 𝟙 _ :=
  (L.sys i).map_id _

theorem move_trans (i : ι) {x y z : X} (p : Path x y) (q : Path y z) (hx : x ∈ U i)
    (hy : y ∈ U i) (hz : z ∈ U i) (hp : ∀ t, p t ∈ U i) (hq : ∀ t, q t ∈ U i)
    (h : ∀ t, p.trans q t ∈ U i) :
    L.move i (p.trans q) hx hz h = L.move i p hx hy hp ≫ L.move i q hy hz hq := by
  have e : pathInside (p.trans q) hx hz h =
      (pathInside p hx hy hp).trans (pathInside q hy hz hq) :=
    Path.ext (funext fun t => Subtype.ext (by
      change p.trans q t = _
      simp only [Path.trans_apply]
      split_ifs <;> rfl))
  unfold move
  rw [e, Path.Homotopic.Quotient.mk_trans]
  exact (L.sys i).map_comp _ _

@[reassoc]
theorem move_symm (i : ι) {x y : X} (p : Path x y) (hx : x ∈ U i) (hy : y ∈ U i)
    (hp : ∀ t, p t ∈ U i) :
    L.move i p hx hy hp ≫ L.move i p.symm hy hx (fun _ => hp _) = 𝟙 _ := by
  unfold move
  rw [← Functor.map_comp]
  refine Eq.trans (congrArg _ ?_) ((L.sys i).map_id _)
  change Path.Homotopic.Quotient.trans _
    (Path.Homotopic.Quotient.mk (pathInside p hx hy hp).symm) = _
  rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  rfl

@[reassoc]
theorem symm_move (i : ι) {x y : X} (p : Path x y) (hx : x ∈ U i) (hy : y ∈ U i)
    (hp : ∀ t, p t ∈ U i) :
    L.move i p.symm hy hx (fun _ => hp _) ≫ L.move i p hx hy hp = 𝟙 _ := by
  have h := L.move_symm i p.symm hy hx fun _ => hp _
  simpa using h

instance (i : ι) {x y : X} (p : Path x y) (hx : x ∈ U i) (hy : y ∈ U i)
    (hp : ∀ t, p t ∈ U i) : IsIso (L.move i p hx hy hp) :=
  ⟨_, L.move_symm i p hx hy hp, L.symm_move i p hx hy hp⟩

@[reassoc]
theorem move_square (i : ι) (G : C(I × I, X)) (hG : ∀ z, G z ∈ U i) {a b c d : X}
    (p : Path a b) (q : Path b d) (r : Path a c) (s : Path c d) (hp : ∀ t, G (t, 0) = p t)
    (hq : ∀ t, G (1, t) = q t) (hr : ∀ t, G (0, t) = r t) (hs : ∀ t, G (t, 1) = s t)
    (ha : a ∈ U i) (hb : b ∈ U i) (hc : c ∈ U i) (hd : d ∈ U i) (mp : ∀ t, p t ∈ U i)
    (mq : ∀ t, q t ∈ U i) (mr : ∀ t, r t ∈ U i) (ms : ∀ t, s t ∈ U i) :
    L.move i p ha hb mp ≫ L.move i q hb hd mq = L.move i r ha hc mr ≫ L.move i s hc hd ms := by
  unfold move
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (quotient_square ⟨fun z => ⟨G z, hG z⟩, G.continuous.subtype_mk hG⟩ _ _ _ _
    (fun t => Subtype.ext (hp t)) (fun t => Subtype.ext (hq t)) (fun t => Subtype.ext (hr t))
    fun t => Subtype.ext (hs t))

variable (D : DeformationCover U)

/-- The transport along a path, computed after a deformation that moves it into a member. -/
def via {p q : CoverPoint U} (γ : Path p.pt q.pt) (μ : D.Idx) (k : ι)
    (hk : ∀ t, D.stop μ (γ t) ∈ U k) :
    (L.sys p.idx).obj ⟨⟨p.pt, p.mem⟩⟩ ⟶ (L.sys q.idx).obj ⟨⟨q.pt, q.mem⟩⟩ :=
  L.move p.idx (D.track μ p.pt) p.mem (D.stop_mem μ p.mem) (fun t => D.track_mem μ t p.mem) ≫
    L.compare p.idx k _ (D.stop_mem μ p.mem) (by have := hk 0; rwa [γ.source] at this) ≫
    L.move k (γ.map (D.stop μ).continuous) (by have := hk 0; rwa [γ.source] at this)
      (by have := hk 1; rwa [γ.target] at this) hk ≫
    L.compare k q.idx _ (by have := hk 1; rwa [γ.target] at this) (D.stop_mem μ q.mem) ≫
    L.move q.idx (D.track μ q.pt).symm (D.stop_mem μ q.mem) q.mem
      (fun t => D.mem μ _ _ _ q.mem)

/-- A second deformation of the deformed path computes the same transport. -/
theorem via_eq_of_cover {p q : CoverPoint U} (γ : Path p.pt q.pt) (μ ρ : D.Idx) (k m : ι)
    (hk : ∀ t, D.stop μ (γ t) ∈ U k)
    (hm : ∀ s t, D.stop ρ (D.deform μ (s, γ t)) ∈ U m)
    (hm₀ : ∀ t, D.stop ρ (γ t) ∈ U m) : L.via D γ μ k hk = L.via D γ ρ m hm₀ := by
  have kx : (D.stop μ p.pt) ∈ U k := by have := hk 0; rwa [γ.source] at this
  have ky : (D.stop μ q.pt) ∈ U k := by have := hk 1; rwa [γ.target] at this
  have mx : ∀ s, D.stop ρ (D.deform μ (s, p.pt)) ∈ U m := fun s => by
    have := hm s 0; rwa [γ.source] at this
  have my : ∀ s, D.stop ρ (D.deform μ (s, q.pt)) ∈ U m := fun s => by
    have := hm s 1; rwa [γ.target] at this
  have mx₁ : D.stop ρ (D.stop μ p.pt) ∈ U m := mx 1
  have my₁ : D.stop ρ (D.stop μ q.pt) ∈ U m := my 1
  let γ' := (γ.map (D.stop μ).continuous).map (D.stop ρ).continuous
  let τx := (D.track μ p.pt).map (D.stop ρ).continuous
  let τy := (D.track μ q.pt).map (D.stop ρ).continuous
  have mx₀ : D.stop ρ p.pt ∈ U m := by simpa [D.deform_zero] using mx 0
  have my₀ : D.stop ρ q.pt ∈ U m := by simpa [D.deform_zero] using my 0
  have hp' : ∀ t, τx t ∈ U p.idx := fun t => D.stop_mem ρ (D.track_mem μ t p.mem)
  have hq' : ∀ t, τy t ∈ U q.idx := fun t => D.stop_mem ρ (D.track_mem μ t q.mem)
  -- the deformed path, deformed again
  have e₁ : L.move k (γ.map (D.stop μ).continuous) kx ky hk ≫
        L.move k (D.track ρ (D.stop μ q.pt)) ky (D.stop_mem ρ ky) (fun t => D.track_mem ρ t ky) =
      L.move k (D.track ρ (D.stop μ p.pt)) kx (D.stop_mem ρ kx) (fun t => D.track_mem ρ t kx) ≫
        L.move k γ' (D.stop_mem ρ kx) (D.stop_mem ρ ky) (fun t => D.stop_mem ρ (hk t)) :=
    L.move_square k (D.sweep ρ (γ.map (D.stop μ).continuous))
      (fun z => D.mem ρ z.2 _ _ (hk z.1)) _ _ _ _ (D.sweep_zero_right ρ _)
      (D.sweep_one_left ρ _) (D.sweep_zero_left ρ _) (fun _ => rfl) _ _ _ _ _ _ _ _
  -- the tracks, deformed
  have ex : ∀ (i : ι) (z : X) (hz : z ∈ U i),
      L.move i (D.track μ z) hz (D.stop_mem μ hz) (fun t => D.track_mem μ t hz) ≫
          L.move i (D.track ρ _) (D.stop_mem μ hz) (D.stop_mem ρ (D.stop_mem μ hz))
            (fun t => D.track_mem ρ t (D.stop_mem μ hz)) =
        L.move i (D.track ρ z) hz (D.stop_mem ρ hz) (fun t => D.track_mem ρ t hz) ≫
          L.move i ((D.track μ z).map (D.stop ρ).continuous) (D.stop_mem ρ hz)
            (D.stop_mem ρ (D.stop_mem μ hz)) (fun t => D.stop_mem ρ (D.track_mem μ t hz)) :=
    fun i z hz => L.move_square i (D.sweep ρ (D.track μ z))
      (fun w => D.mem ρ w.2 _ _ (D.mem μ w.1 _ _ hz)) _ _ _ _ (D.sweep_zero_right ρ _)
      (D.sweep_one_left ρ _) (D.sweep_zero_left ρ _) (fun _ => rfl) _ _ _ _ _ _ _ _
  -- the path and the tracks inside the last member
  have e₂ : L.move m (γ.map (D.stop ρ).continuous) mx₀ my₀ hm₀ ≫
        L.move m τy my₀ my₁ (fun t => my t) =
      L.move m τx mx₀ mx₁ (fun t => mx t) ≫
        L.move m γ' mx₁ my₁ (fun t => hm 1 t) :=
    L.move_square m ((D.stop ρ).comp (D.sweep μ γ))
      (fun z => hm z.2 z.1) (γ.map (D.stop ρ).continuous) τy τx γ'
      (fun t => congrArg (D.stop ρ) (D.sweep_zero_right μ γ t))
      (fun t => congrArg (D.stop ρ) (D.sweep_one_left μ γ t))
      (fun t => congrArg (D.stop ρ) (D.sweep_zero_left μ γ t)) (fun _ => rfl) _ _ _ _ _ _ _ _
  unfold via
  -- insert the second deformation after the first
  rw [← Category.comp_id (L.move k (γ.map (D.stop μ).continuous) kx ky hk),
    ← L.move_symm k (D.track ρ (D.stop μ q.pt)) ky (D.stop_mem ρ ky) (fun t => D.track_mem ρ t ky),
    ← Category.assoc (L.move k (γ.map (D.stop μ).continuous) kx ky hk), e₁]
  simp only [Category.assoc]
  rw [← L.move_comm_assoc p.idx k (D.track ρ (D.stop μ p.pt)) (D.stop_mem μ p.mem)
      (D.stop_mem ρ (D.stop_mem μ p.mem)) (fun t => D.track_mem ρ t (D.stop_mem μ p.mem)),
    reassoc_of% (ex p.idx p.pt p.mem)]
  rw [L.move_comm_assoc k q.idx (D.track ρ (D.stop μ q.pt)).symm (D.stop_mem ρ ky) ky
      (fun t => D.mem ρ _ _ _ ky) (D.stop_mem ρ (D.stop_mem μ q.mem)) (D.stop_mem μ q.mem)
      (fun t => D.mem ρ _ _ _ (D.stop_mem μ q.mem))]
  -- pass to the last member
  rw [← L.compare_comp'_assoc p.idx m k _ (D.stop_mem ρ (D.stop_mem μ p.mem)) mx₁
      (D.stop_mem ρ kx),
    ← L.move_comm_assoc m k γ' mx₁ my₁ (fun t => hm 1 t) (D.stop_mem ρ kx) (D.stop_mem ρ ky)
      (fun t => D.stop_mem ρ (hk t)),
    L.compare_comp'_assoc m k q.idx _ my₁ (D.stop_mem ρ ky)
      (D.stop_mem ρ (D.stop_mem μ q.mem)),
    L.move_comm_assoc p.idx m τx (D.stop_mem ρ p.mem) (D.stop_mem ρ (D.stop_mem μ p.mem))
      hp' mx₀ mx₁ (fun t => mx t), ← reassoc_of% e₂,
    L.move_comm_assoc m q.idx τy my₀ my₁ (fun t => my t) (D.stop_mem ρ q.mem)
      (D.stop_mem ρ (D.stop_mem μ q.mem)) hq']
  congr 4
  -- the end point
  rw [← cancel_epi (L.move q.idx (D.track ρ q.pt) q.mem (D.stop_mem ρ q.mem)
      (fun t => D.track_mem ρ t q.mem)), ← reassoc_of% (ex q.idx q.pt q.mem), L.move_symm_assoc,
    L.move_symm, L.move_symm]

/-- The transport does not depend on the deformation. -/
theorem via_eq_via {p q : CoverPoint U} (γ : Path p.pt q.pt) (μ μ' : D.Idx) (k k' : ι)
    (hk : ∀ t, D.stop μ (γ t) ∈ U k) (hk' : ∀ t, D.stop μ' (γ t) ∈ U k') :
    L.via D γ μ k hk = L.via D γ μ' k' hk' := by
  obtain ⟨ρ, m, hm⟩ := D.exists_deform ((I × I) ⊕ (I × I))
    ⟨Sum.elim (fun z => D.deform μ (z.1, γ z.2)) fun z => D.deform μ' (z.1, γ z.2),
      Continuous.sumElim (by fun_prop) (by fun_prop)⟩
  have h₁ : ∀ s t, D.stop ρ (D.deform μ (s, γ t)) ∈ U m := fun s t => hm (Sum.inl (s, t))
  have h₂ : ∀ s t, D.stop ρ (D.deform μ' (s, γ t)) ∈ U m := fun s t => hm (Sum.inr (s, t))
  have h₀ : ∀ t, D.stop ρ (γ t) ∈ U m := fun t => by simpa [D.deform_zero] using h₁ 0 t
  rw [L.via_eq_of_cover D γ μ ρ k m hk h₁ h₀, L.via_eq_of_cover D γ μ' ρ k' m hk' h₂ h₀]

theorem exists_via_mem {p q : CoverPoint U} (γ : Path p.pt q.pt) :
    ∃ (μ : D.Idx) (k : ι), ∀ t, D.stop μ (γ t) ∈ U k :=
  D.exists_deform I ⟨γ, γ.continuous⟩

/-- The transport along a path. -/
def transport {p q : CoverPoint U} (γ : Path p.pt q.pt) :
    (L.sys p.idx).obj ⟨⟨p.pt, p.mem⟩⟩ ⟶ (L.sys q.idx).obj ⟨⟨q.pt, q.mem⟩⟩ :=
  L.via D γ (exists_via_mem D γ).choose (exists_via_mem D γ).choose_spec.choose
    (exists_via_mem D γ).choose_spec.choose_spec

theorem transport_eq_via {p q : CoverPoint U} (γ : Path p.pt q.pt) (μ : D.Idx) (k : ι)
    (hk : ∀ t, D.stop μ (γ t) ∈ U k) : L.transport D γ = L.via D γ μ k hk :=
  L.via_eq_via D γ _ _ _ _ _ _

/-- Homotopic paths have the same transport. -/
theorem transport_homotopic {p q : CoverPoint U} {γ γ' : Path p.pt q.pt}
    (h : Path.Homotopic γ γ') : L.transport D γ = L.transport D γ' := by
  obtain ⟨H⟩ := h
  obtain ⟨μ, k, hk⟩ := D.exists_deform (I × I) H.toContinuousMap
  have h₀ : ∀ t, D.stop μ (γ t) ∈ U k := fun t => H.apply_zero t ▸ hk (0, t)
  have h₁ : ∀ t, D.stop μ (γ' t) ∈ U k := fun t => H.apply_one t ▸ hk (1, t)
  have kx : D.stop μ (p.pt) ∈ U k := by have := h₀ 0; rwa [γ.source] at this
  have ky : D.stop μ (q.pt) ∈ U k := by have := h₀ 1; rwa [γ.target] at this
  rw [L.transport_eq_via D γ μ k h₀, L.transport_eq_via D γ' μ k h₁]
  unfold via
  congr 3
  have e := L.move_square k ((D.stop μ).comp (H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩))
    (fun z => hk (z.2, z.1)) (γ.map (D.stop μ).continuous) (Path.refl _) (Path.refl _)
    (γ'.map (D.stop μ).continuous) (fun t => by simp) (fun t => by simp) (fun t => by simp)
    (fun t => by simp) kx ky kx ky h₀ (fun _ => ky) (fun _ => kx) h₁
  rwa [L.move_refl, L.move_refl, Category.comp_id, Category.id_comp] at e

/-- Inside a member the transport is that of the member. -/
theorem transport_eq_move (i : ι) {x y : X} (γ : Path x y) (hx : x ∈ U i) (hy : y ∈ U i)
    (h : ∀ t, γ t ∈ U i) :
    L.transport D (p := ⟨i, x, hx⟩) (q := ⟨i, y, hy⟩) γ = L.move i γ hx hy h := by
  obtain ⟨μ, k, hk⟩ := exists_via_mem D (p := ⟨i, x, hx⟩) (q := ⟨i, y, hy⟩) γ
  have kx : D.stop μ x ∈ U k := by simpa using hk 0
  have ky : D.stop μ y ∈ U k := by simpa using hk 1
  rw [L.transport_eq_via D _ μ k hk]
  unfold via
  dsimp only
  rw [← L.move_comm_assoc i k (γ.map (D.stop μ).continuous) (D.stop_mem μ hx)
      (D.stop_mem μ hy) (fun t => D.stop_mem μ (h t)) kx ky hk, L.compare_comp'_assoc,
    L.compare_self, Category.id_comp,
    ← L.move_square_assoc i (D.sweep μ γ) (fun z => D.mem μ z.2 _ _ (h z.1)) γ (D.track μ y)
      (D.track μ x) (γ.map (D.stop μ).continuous) (D.sweep_zero_right μ γ)
      (D.sweep_one_left μ γ) (D.sweep_zero_left μ γ) (fun _ => rfl) hx hy (D.stop_mem μ hx)
      (D.stop_mem μ hy) h
      (fun t => D.track_mem μ t hy) (fun t => D.track_mem μ t hx) (fun t => D.stop_mem μ (h t)),
    L.move_symm, Category.comp_id]

/-- At one point the transport is the comparison. -/
theorem transport_refl (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    L.transport D (p := ⟨i, x, hi⟩) (q := ⟨j, x, hj⟩) (Path.refl x) = L.compare i j x hi hj := by
  obtain ⟨μ, k, hk⟩ := exists_via_mem D (p := ⟨i, x, hi⟩) (q := ⟨j, x, hj⟩) (Path.refl x)
  rw [L.transport_eq_via D _ μ k hk]
  unfold via
  have e : (Path.refl x).map (D.stop μ).continuous = Path.refl _ := Path.ext (funext fun _ => rfl)
  simp only [e, L.move_refl, Category.id_comp, L.compare_comp'_assoc]
  rw [L.move_comm_assoc i j (D.track μ x) hi (D.stop_mem μ hi) (fun t => D.track_mem μ t hi) hj
    (D.stop_mem μ hj) (fun t => D.track_mem μ t hj), L.move_symm, Category.comp_id]

/-- The transport of a composite path is the composite. -/
theorem transport_trans {p q r : CoverPoint U} (γ : Path p.pt q.pt) (δ : Path q.pt r.pt) :
    L.transport D (γ.trans δ) = L.transport D γ ≫ L.transport D δ := by
  obtain ⟨μ, k, hk⟩ := exists_via_mem D (γ.trans δ)
  have hr : Set.range (γ.trans δ) = Set.range γ ∪ Set.range δ := γ.trans_range δ
  have hγ : ∀ t, D.stop μ (γ t) ∈ U k := fun t => by
    obtain ⟨s, hs⟩ : γ t ∈ Set.range (γ.trans δ) := hr ▸ Or.inl ⟨t, rfl⟩
    exact hs ▸ hk s
  have hδ : ∀ t, D.stop μ (δ t) ∈ U k := fun t => by
    obtain ⟨s, hs⟩ : δ t ∈ Set.range (γ.trans δ) := hr ▸ Or.inr ⟨t, rfl⟩
    exact hs ▸ hk s
  have kx : D.stop μ (p.pt) ∈ U k := by have := hγ 0; rwa [γ.source] at this
  have ky : D.stop μ (q.pt) ∈ U k := by have := hγ 1; rwa [γ.target] at this
  have kz : D.stop μ (r.pt) ∈ U k := by have := hδ 1; rwa [δ.target] at this
  rw [L.transport_eq_via D _ μ k hk, L.transport_eq_via D γ μ k hγ,
    L.transport_eq_via D δ μ k hδ]
  unfold via
  simp only [Category.assoc, Path.map_trans]
  rw [L.move_trans k _ _ kx ky kz hγ hδ,
    L.symm_move_assoc q.idx (D.track μ q.pt) q.mem (D.stop_mem μ q.mem)
      (fun t => D.track_mem μ t q.mem)]
  rw [L.compare_comp'_assoc, L.compare_self, Category.id_comp]
  simp only [Category.assoc]

/-- The functor on the classes of paths between points of the members. -/
def functor : CoverPoints U ⥤ C where
  obj p := (L.sys p.idx).obj ⟨⟨p.pt, p.mem⟩⟩
  map {p q} f := Quotient.liftOn f.hom (fun γ : Path p.pt q.pt => L.transport D γ)
    fun _ _ h => L.transport_homotopic D h
  map_id p := (L.transport_refl D p.idx p.idx p.pt p.mem p.mem).trans (L.compare_self _ _ _)
  map_comp {p q r} f g := by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    induction f using Quotient.inductionOn with | h γ =>
    induction g using Quotient.inductionOn with | h δ =>
    exact L.transport_trans D γ δ

/-- Inside a member the glued functor is that of the member. -/
theorem functor_map_of_mem (i : ι) {x y : X} (γ : Path x y) (hx : x ∈ U i) (hy : y ∈ U i)
    (h : ∀ t, γ t ∈ U i) :
    (L.functor D).map (CoverPoints.pathHom (p := ⟨i, x, hx⟩) (q := ⟨i, y, hy⟩) γ) =
      L.move i γ hx hy h :=
  L.transport_eq_move D i γ hx hy h

/-- Between two members at one point the glued functor is the comparison. -/
theorem functor_map_switch (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    (L.functor D).map (CoverPoints.pathHom (p := ⟨i, x, hi⟩) (q := ⟨j, x, hj⟩) (Path.refl x)) =
      L.compare i j x hi hj :=
  L.transport_refl D i j x hi hj

end LocalSystems

namespace DeformationCover

variable (D : DeformationCover U) {C : Type u} [Category.{v} C]

include D in
/-- A morphism is a composite of tracks, changes of member and a path inside a member. -/
theorem exists_decomposition {p q : CoverPoints U} (f : p ⟶ q) :
    ∃ (x y : X) (k : ι) (hpx : x ∈ U p.idx) (hqy : y ∈ U q.idx) (hkx : x ∈ U k)
      (hky : y ∈ U k) (α : Path p.pt x) (β : Path x y) (δ : Path y q.pt),
      (∀ t, α t ∈ U p.idx) ∧ (∀ t, β t ∈ U k) ∧ (∀ t, δ t ∈ U q.idx) ∧
        f = CoverPoints.pathHom (q := ⟨p.idx, x, hpx⟩) α ≫
          CoverPoints.pathHom (q := ⟨k, x, hkx⟩) (Path.refl x) ≫
          CoverPoints.pathHom (q := ⟨k, y, hky⟩) β ≫
          CoverPoints.pathHom (q := ⟨q.idx, y, hqy⟩) (Path.refl y) ≫ CoverPoints.pathHom δ := by
  obtain ⟨f⟩ := f
  induction f using Quotient.inductionOn with | h γ =>
  obtain ⟨μ, k, hk⟩ := D.exists_deform I ⟨γ, γ.continuous⟩
  refine ⟨D.stop μ (p.pt), D.stop μ (q.pt), k, D.stop_mem μ p.mem,
    D.stop_mem μ q.mem, by simpa [stop_apply] using hk 0, by simpa [stop_apply] using hk 1,
    D.track μ p.pt,
    γ.map (D.stop μ).continuous, (D.track μ q.pt).symm, fun t => D.mem μ t _ _ p.mem, hk,
    fun t => D.mem μ _ _ _ q.mem, InducedCategory.hom_ext ?_⟩
  refine (D.mk_eq_track_trans μ γ).trans ?_
  simp only [InducedCategory.comp_hom, InducedCategory.homMk_hom, FundamentalGroupoid.comp_eq,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.mk_symm]

include D in
/-- Naturality of maps between two functors is seen inside the members and at common points. -/
theorem naturality_of_local (F G : CoverPoints U ⥤ C) (app : ∀ p, F.obj p ⟶ G.obj p)
    (hmove : ∀ i {x y : X} (γ : Path x y) (hx : x ∈ U i) (hy : y ∈ U i),
      (∀ t, γ t ∈ U i) →
        F.map (CoverPoints.pathHom (p := ⟨i, x, hx⟩) (q := ⟨i, y, hy⟩) γ) ≫ app ⟨i, y, hy⟩ =
          app ⟨i, x, hx⟩ ≫ G.map (CoverPoints.pathHom (p := ⟨i, x, hx⟩) (q := ⟨i, y, hy⟩) γ))
    (hswitch : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      F.map (CoverPoints.pathHom (p := ⟨i, x, hi⟩) (q := ⟨j, x, hj⟩) (Path.refl x)) ≫
          app ⟨j, x, hj⟩ =
        app ⟨i, x, hi⟩ ≫
          G.map (CoverPoints.pathHom (p := ⟨i, x, hi⟩) (q := ⟨j, x, hj⟩) (Path.refl x)))
    {p q : CoverPoints U} (f : p ⟶ q) : F.map f ≫ app q = app p ≫ G.map f := by
  obtain ⟨x, y, k, hpx, hqy, hkx, hky, α, β, δ, hα, hβ, hδ, rfl⟩ := D.exists_decomposition f
  simp only [Functor.map_comp]
  exact (CommSq.horiz_comp ⟨hmove p.idx α p.mem hpx hα⟩ (CommSq.horiz_comp
    ⟨hswitch p.idx k x hpx hkx⟩ (CommSq.horiz_comp ⟨hmove k β hkx hky hβ⟩
      (CommSq.horiz_comp ⟨hswitch k q.idx y hky hqy⟩ ⟨hmove q.idx δ hqy q.mem hδ⟩)))).w

end DeformationCover

end FactorizationHomology.Bridge

end
