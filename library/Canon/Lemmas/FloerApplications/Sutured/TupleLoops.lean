/-
Loops of tuples of points on a surface that need not be connected.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PathHomotopy
import Canon.Lemmas.FloerAnalysis.CLS.PathPotential
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Loops of tuples on a surface with several components

A tuple of loops on a surface gives a loop of the symmetric product.  Loops of entries that
share a component with another entry commute there with all others and move to that entry.  So
the loop of the symmetric product is trivial once the loops of entries alone in their components
are trivial and all additive invariants of paths sum to zero on the tuple.  An entry alone in its
component can be read from the symmetric product by a continuous map.

## Main results

* `FarFloer.TupleLoops.tupleClass_eq_refl`: the criterion.
* `FarFloer.TupleLoops.exists_entryMap`: the entry alone in its component.
-/

open Set Topology FloerAnalysis
open scoped unitInterval

noncomputable section

namespace FarFloer.TupleLoops

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The hom from tuples of loops to loops of the symmetric product. -/
def loopsHom (o : Fin d → S) :
    (∀ k, FundamentalGroup S (o k)) →*
      FundamentalGroup (SymmetricProductSpace S d) (SymmetricProductSpace.mk o) where
  toFun g := FundamentalGroup.fromPath
    (PathHomotopy.tupleClass fun k => FundamentalGroup.toPath (g k))
  map_one' := by
    change (Path.Homotopic.pi fun k => Path.Homotopic.Quotient.refl (o k)).map _ = _
    rw [show (fun k => Path.Homotopic.Quotient.refl (o k)) =
      fun k => Path.Homotopic.Quotient.mk (Path.refl (o k)) from rfl, Path.Homotopic.pi_lift]
    rfl
  map_mul' g h := by
    change PathHomotopy.tupleClass (fun k =>
      (FundamentalGroup.toPath (h k)).trans (FundamentalGroup.toPath (g k))) = _
    rw [PathHomotopy.tupleClass_trans]
    rfl

/-- Equal points have the same loops. -/
def loopCast {x y : S} (h : x = y) : FundamentalGroup S x →* FundamentalGroup S y :=
  h ▸ MonoidHom.id _

/-- A loop may be moved to an entry at the same point. -/
theorem loopsHom_mulSingle_loopCast (o : Fin d → S) {i j : Fin d} (h : o i = o j)
    (a : FundamentalGroup S (o i)) :
    loopsHom o (Pi.mulSingle j (loopCast h a)) = loopsHom o (Pi.mulSingle i a) := by
  classical
  rcases eq_or_ne i j with rfl | hne
  · rfl
  obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have hcast : ∀ (y : S) (e : o i = y),
      loopCast e (Path.Homotopic.Quotient.mk P) = .mk (P.cast e.symm e.symm) := by
    rintro y rfl
    rfl
  have hsingle : ∀ (k : Fin d) (Q : Path (o k) (o k)),
      loopsHom o (Pi.mulSingle k (Path.Homotopic.Quotient.mk Q)) =
        .mk (PathHomotopy.tuplePath
          (Function.update (fun l => Path.refl (o l)) k Q)) := fun k Q => by
    change PathHomotopy.tupleClass _ = _
    rw [← PathHomotopy.tupleClass_mk]
    refine congrArg PathHomotopy.tupleClass (funext fun l => ?_)
    rcases eq_or_ne l k with rfl | hl
    · rw [Pi.mulSingle_eq_same, Function.update_self]
    · rw [Pi.mulSingle_eq_of_ne hl, Function.update_of_ne hl]
      rfl
  rw [hcast _ h, hsingle, hsingle]
  have hupd : ∀ (k : Fin d) (Q : Path (o k) (o k)) (l : Fin d) (t : I), l = k →
      Function.update (fun l => Path.refl (o l)) k Q l t = Q t := by
    rintro k Q l t rfl
    rw [Function.update_self]
  have hfix : ∀ (k : Fin d) (Q : Path (o k) (o k)) (l : Fin d) (t : I), l ≠ k →
      Function.update (fun l => Path.refl (o l)) k Q l t = o l := by
    intro k Q l t hl
    rw [Function.update_of_ne hl]
    rfl
  refine congrArg _ (Path.ext (funext fun t => ?_))
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.swap i j, funext fun l => ?_⟩
  change Function.update (fun l => Path.refl (o l)) i P l t =
    Function.update (fun l => Path.refl (o l)) j (P.cast h.symm h.symm) (Equiv.swap i j l) t
  rcases eq_or_ne l i with rfl | hli
  · rw [hupd _ _ _ _ rfl, hupd _ _ _ _ (Equiv.swap_apply_left l j)]
    rfl
  rcases eq_or_ne l j with rfl | hlj
  · rw [hfix _ _ _ _ hli, hfix _ _ _ _ (by rw [Equiv.swap_apply_right]; exact hne),
      Equiv.swap_apply_right, h]
  · rw [hfix _ _ _ _ hli, hfix _ _ _ _ (by rwa [Equiv.swap_apply_of_ne_of_ne hli hlj]),
      Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- A loop of an entry that shares its point commutes with the loops of all entries. -/
theorem commute_loopsHom_mulSingle (o : Fin d → S) {i l : Fin d} (hli : l ≠ i) (h : o i = o l)
    (a : FundamentalGroup S (o i)) (j : Fin d) (b : FundamentalGroup S (o j)) :
    Commute (loopsHom o (Pi.mulSingle i a)) (loopsHom o (Pi.mulSingle j b)) := by
  rcases eq_or_ne j i with rfl | hji
  · rw [← loopsHom_mulSingle_loopCast o h a]
    exact (Pi.mulSingle_commute (f := fun k => FundamentalGroup S (o k)) hli _ _).map (loopsHom o)
  · exact (Pi.mulSingle_commute (f := fun k => FundamentalGroup S (o k)) hji.symm _ _).map
      (loopsHom o)

variable [LocallyPathConnectedSpace S]

/-- A point of a component and a point of that component are joined. -/
theorem joined_of_mk_eq {x y : S} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    Joined x y := by
  have hy : y ∈ connectedComponent x :=
    ConnectedComponents.coe_eq_coe'.1 h.symm
  rwa [← pathComponent_eq_connectedComponent] at hy

/-- A point of each component. -/
def base (C : ConnectedComponents S) : S :=
  (ConnectedComponents.surjective_coe C).choose

omit [LocallyPathConnectedSpace S] in
/-- The point lies in its component. -/
theorem mk_base (C : ConnectedComponents S) : ConnectedComponents.mk (base C) = C :=
  (ConnectedComponents.surjective_coe C).choose_spec

/-- A class of paths from the point of a component to any point of it. -/
def ray {C : ConnectedComponents S} {x : S} (h : ConnectedComponents.mk x = C) :
    Path.Homotopic.Quotient (base C) x :=
  .mk (joined_of_mk_eq ((mk_base C).trans h.symm)).somePath

omit [LocallyPathConnectedSpace S] in
/-- Paths stay in their component. -/
theorem mk_eq_of_path {x y : S} (γ : Path x y) :
    ConnectedComponents.mk y = ConnectedComponents.mk x :=
  ConnectedComponents.coe_eq_coe'.2 <|
    (isConnected_range γ.continuous).isPreconnected.subset_connectedComponent ⟨0, γ.source⟩
      ⟨1, γ.target⟩

/-- A loop at the point of a component of a class of paths in it, closed up by the rays. -/
def closeUp {C : ConnectedComponents S} {x y : S} (hx : ConnectedComponents.mk x = C)
    (hy : ConnectedComponents.mk y = C) (γ : Path.Homotopic.Quotient x y) :
    FundamentalGroup S (base C) :=
  FundamentalGroup.fromPath (((ray hx).trans γ).trans (ray hy).symm)

open Classical in
/-- The additive invariant of paths of a component: the abelianised loop of a path in it, and zero
on the other paths. -/
def componentValue (C : ConnectedComponents S) ⦃x y : S⦄ (γ : Path x y) :
    Additive (Abelianization (FundamentalGroup S (base C))) :=
  if hx : ConnectedComponents.mk x = C then
    Additive.ofMul (Abelianization.of
      (closeUp hx ((mk_eq_of_path γ).trans hx) (.mk γ)))
  else 0

/-- It is an additive invariant of paths. -/
theorem isPathInvariant_componentValue (C : ConnectedComponents S) :
    IsPathInvariant (componentValue C) := by
  refine ⟨fun {x y z} p q => ?_, fun {x y p q} h => ?_⟩
  · by_cases hx : ConnectedComponents.mk x = C
    · have hy := (mk_eq_of_path p).trans hx
      simp only [componentValue, dif_pos hx, dif_pos hy]
      rw [← ofMul_mul, ← map_mul]
      refine congrArg Additive.ofMul ?_
      rw [map_mul, mul_comm, ← map_mul, FundamentalGroup.mul_def]
      refine congrArg Abelianization.of ?_
      change ((ray hx).trans (.mk (p.trans q))).trans (ray _).symm =
        (((ray hx).trans (.mk p)).trans (ray hy).symm).trans
          (((ray hy).trans (.mk q)).trans (ray _).symm)
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (ray hy).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    · have hy : ConnectedComponents.mk y ≠ C := fun h => hx ((mk_eq_of_path p).symm.trans h)
      simp [componentValue, dif_neg hx, dif_neg hy]
  · simp only [componentValue, Path.Homotopic.Quotient.eq.2 h]

/-- **The criterion.**  A tuple of loops gives the trivial loop of the symmetric product when the
loops of entries alone in their components are trivial and every additive invariant of paths sums
to zero on the tuple. -/
theorem tupleClass_eq_refl {p : Fin d → S} (g : ∀ k, Path (p k) (p k))
    (halone : ∀ i, (∀ j ≠ i, ConnectedComponents.mk (p j) ≠ ConnectedComponents.mk (p i)) →
      (g i).Homotopic (Path.refl _))
    (hsum : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃x y : S⦄, Path x y → G),
      IsPathInvariant Θ → ∑ k, Θ (g k) = 0) :
    PathHomotopy.tupleClass (fun k => .mk (g k)) =
      Path.Homotopic.Quotient.refl (SymmetricProductSpace.mk p) := by
  classical
  set c : Fin d → ConnectedComponents S := fun k => ConnectedComponents.mk (p k)
  set o : Fin d → S := fun k => base (c k)
  set R : ∀ k, Path.Homotopic.Quotient (o k) (p k) := fun k => ray (C := c k) rfl
  set g' : ∀ k, FundamentalGroup S (o k) := fun k =>
    closeUp (C := c k) rfl rfl (.mk (g k))
  -- it is enough that the loop at the points of the components is trivial
  suffices h : loopsHom o g' = 1 by
    have e : ((PathHomotopy.tupleClass R).trans
        (PathHomotopy.tupleClass fun k => .mk (g k))).trans (PathHomotopy.tupleClass R).symm =
          Path.Homotopic.Quotient.refl _ := by
      rw [← PathHomotopy.tupleClass_symm, ← PathHomotopy.tupleClass_trans,
        ← PathHomotopy.tupleClass_trans]
      exact h
    have := congrArg (fun r => ((PathHomotopy.tupleClass R).symm.trans r).trans
      (PathHomotopy.tupleClass R)) e
    simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_assoc _ (PathHomotopy.tupleClass R).symm
        (PathHomotopy.tupleClass R)] using this
  -- the loops of shared entries
  set shared : Fin d → Prop := fun i => ∃ l ≠ i, c l = c i
  set gen : Set (FundamentalGroup (SymmetricProductSpace S d) (SymmetricProductSpace.mk o)) :=
    {z | ∃ i a, shared i ∧ loopsHom o (Pi.mulSingle i a) = z}
  have hgen : ∀ x ∈ gen, ∀ y ∈ gen, x * y = y * x := by
    rintro _ ⟨i, a, ⟨l, hli, hl⟩, rfl⟩ _ ⟨j, b, -, rfl⟩
    exact commute_loopsHom_mulSingle o hli (congrArg base hl.symm) a j b
  set N := Subgroup.closure gen
  let _ : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun x y => Subtype.ext <| by
        have h₁ : gen ⊆ (Subgroup.centralizer gen : Set _) := fun x hx y hy => (hgen x hx y hy).symm
        have h₂ : (x : FundamentalGroup _ _) ∈ Subgroup.centralizer gen :=
          (Subgroup.closure_le _).2 h₁ x.2
        have h₃ : gen ⊆ (Subgroup.centralizer
            ({x.1} : Set _) : Set _) := by
          intro y hy z hz
          rw [mem_singleton_iff.1 hz]
          exact (h₂ y hy).symm
        exact ((Subgroup.closure_le _).2 h₃ y.2 _ rfl) }
  let F : ∀ i, FundamentalGroup S (o i) →* N := fun i =>
    if hi : shared i then
      ((loopsHom o).comp (MonoidHom.mulSingle _ i)).codRestrict N
        fun a => Subgroup.subset_closure ⟨i, a, hi, rfl⟩
    else 1
  let kill : (∀ k, FundamentalGroup S (o k)) →* ∀ k, FundamentalGroup S (o k) :=
    { toFun := fun v k => if shared k then v k else 1
      map_one' := funext fun k => by simp
      map_mul' := fun v w => funext fun k => by by_cases hk : shared k <;> simp [hk] }
  let Ψ : (∀ k, FundamentalGroup S (o k)) →* N :=
    { toFun := fun v => ∏ k, F k (v k)
      map_one' := Finset.prod_eq_one fun k _ => map_one (F k)
      map_mul' := fun v w =>
        (Finset.prod_congr rfl fun k _ => map_mul (F k) (v k) (w k)).trans Finset.prod_mul_distrib }
  have hΨ : (loopsHom o).comp kill = N.subtype.comp Ψ := by
    refine MonoidHom.pi_ext fun i a => ?_
    have hk : kill (Pi.mulSingle i a) = if shared i then Pi.mulSingle i a else 1 := by
      funext k
      rcases eq_or_ne k i with rfl | hki
      · split_ifs with hk <;> simp [kill, hk]
      · split_ifs <;> simp [kill, hki]
    have hp : Ψ (Pi.mulSingle i a) = F i a :=
      (Finset.prod_eq_single i
        (fun k _ hk => by rw [Pi.mulSingle_eq_of_ne hk]; exact map_one (F k))
        fun h => absurd (Finset.mem_univ i) h).trans (by rw [Pi.mulSingle_eq_same])
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hk, hp]
    by_cases hi : shared i
    · rw [if_pos hi, show F i = _ from dif_pos hi]
      rfl
    · rw [if_neg hi, show F i = 1 from dif_neg hi]
      simp
  have hkill : kill g' = g' := by
    funext k
    show (if shared k then g' k else 1) = g' k
    split_ifs with hk
    · rfl
    · have hk' : ∀ j ≠ k, c j ≠ c k := fun j hj he => hk ⟨j, hj, he⟩
      show (1 : FundamentalGroup S (o k)) = _
      simp only [g', closeUp, Path.Homotopic.Quotient.eq.2 (halone k hk')]
      rw [show Path.Homotopic.Quotient.mk (Path.refl (p k)) =
        Path.Homotopic.Quotient.refl (p k) from rfl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.trans_symm]
      rfl
  suffices hone : Ψ g' = 1 by
    have := DFunLike.congr_fun hΨ g'
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hkill, hone] at this
    exact this
  -- one component at a time
  show ∏ k, F k (g' k) = 1
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ.image c)
    (fun k hk => Finset.mem_image_of_mem c hk)]
  refine Finset.prod_eq_one fun C hC => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hC
  have hmove : ∀ k, c k = c l → F k (g' k) =
      Abelianization.lift (F l) (Additive.toMul (componentValue (c l) (g k))) := by
    intro k hk
    simp only [componentValue, dif_pos (show ConnectedComponents.mk (p k) = c l from hk),
      toMul_ofMul, Abelianization.lift_apply_of]
    have hcast : ∀ (C : ConnectedComponents S) (e : c k = C),
        closeUp (C := C) e e (Path.Homotopic.Quotient.mk (g k)) =
          loopCast (congrArg base e) (g' k) := by
      rintro C rfl
      rfl
    rw [hcast _ hk]
    rcases eq_or_ne k l with rfl | hkl
    · rfl
    · have hk' : shared k := ⟨l, hkl.symm, hk.symm⟩
      have hl' : shared l := ⟨k, hkl, hk⟩
      rw [show F k = _ from dif_pos hk', show F l = _ from dif_pos hl']
      exact Subtype.ext (loopsHom_mulSingle_loopCast o (congrArg base hk) (g' k)).symm
  rw [Finset.prod_congr rfl fun k hk => hmove k (Finset.mem_filter.1 hk).2, ← map_prod, ← toMul_sum,
    Finset.sum_filter_of_ne fun k _ hne => ?_, hsum _ _ (isPathInvariant_componentValue (c l))]
  · simp
  · by_contra hk
    exact hne (dif_neg hk)

omit [LocallyPathConnectedSpace S] in
/-- **An entry alone in its component** is read from the symmetric product by a continuous map. -/
theorem exists_entryMap [LocallyConnectedSpace S] {p : Fin d → S} {i : Fin d}
    (halone : ∀ j ≠ i, ConnectedComponents.mk (p j) ≠ ConnectedComponents.mk (p i)) :
    ∃ Φ : C(SymmetricProductSpace S d, S), ∀ q : Fin d → S,
      (∀ j, ConnectedComponents.mk (q j) = ConnectedComponents.mk (p j)) →
        Φ (SymmetricProductSpace.mk q) = q i := by
  classical
  set C : Set S := connectedComponent (p i)
  have hC : IsClopen C := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let e : (Fin d → S) → S := fun q => if h : ∃! j, q j ∈ C then q h.exists.choose else p i
  have hval : ∀ (q : Fin d → S) (j : Fin d), (∀ k, q k ∈ C ↔ k = j) → e q = q j := fun q j hq => by
    have h : ∃! k, q k ∈ C := ⟨j, (hq j).2 rfl, fun k hk => (hq k).1 hk⟩
    simp only [e, dif_pos h]
    exact congrArg q ((hq _).1 h.exists.choose_spec)
  have hcont : Continuous e := continuous_iff_continuousAt.2 fun q => by
    have hev : ∀ᶠ q' in 𝓝 q, ∀ k, (q' k ∈ C ↔ q k ∈ C) := by
      refine Filter.eventually_all.2 fun k => ?_
      by_cases hk : q k ∈ C
      · filter_upwards [(continuous_apply k).continuousAt.eventually_mem (hC.2.mem_nhds hk)]
          with q' hq'
        exact iff_of_true hq' hk
      · filter_upwards [(continuous_apply k).continuousAt.eventually_mem
          (hC.1.isOpen_compl.mem_nhds hk)] with q' hq'
        exact iff_of_false hq' hk
    by_cases h : ∃! j, q j ∈ C
    · refine ((continuous_apply h.exists.choose).continuousAt).congr ?_
      filter_upwards [hev] with q' hq'
      exact (hval q' _ fun k => (hq' k).trans
        ⟨fun hk => h.unique hk h.exists.choose_spec, fun hk => hk ▸ h.exists.choose_spec⟩).symm
    · refine (continuousAt_const (y := p i)).congr ?_
      filter_upwards [hev] with q' hq'
      simp only [e]
      rw [dif_neg fun h' => h (by simpa only [hq'] using h')]
  have hperm : ∀ q q' : Fin d → S,
      SymmetricProductSpace.mk q = SymmetricProductSpace.mk q' → e q = e q' := by
    intro q q' hqq
    obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q q').1 hqq
    by_cases h : ∃! j, q j ∈ C
    · obtain ⟨j, hj, hj'⟩ := h
      rw [hval q j fun k => ⟨hj' k, fun hk => hk ▸ hj⟩,
        hval (q ∘ τ) (τ.symm j) fun k =>
          ⟨fun hk => by rw [← hj' _ hk, Equiv.symm_apply_apply],
            fun hk => by rw [hk, Function.comp_apply, Equiv.apply_symm_apply]; exact hj⟩]
      simp
    · simp only [e]
      rw [dif_neg h, dif_neg fun h' : ∃! j, (q ∘ τ) j ∈ C => h (τ.existsUnique_congr_right.1 h')]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : C(SymmetricProductSpace S d, S),
      ∀ q, Φ (SymmetricProductSpace.mk q) = e q := by
    refine ⟨⟨fun s => e (SymmetricProductSpace.mk_surjective s).choose, ?_⟩, fun q =>
      hperm _ _ (SymmetricProductSpace.mk_surjective _).choose_spec⟩
    rw [SymmetricProductSpace.isQuotientMap_mk.continuous_iff]
    exact hcont.congr fun q =>
      (hperm _ _
        (SymmetricProductSpace.mk_surjective (SymmetricProductSpace.mk q)).choose_spec).symm
  refine ⟨Φ, fun q hq => (hΦ q).trans (hval q i fun k => ?_)⟩
  constructor
  · intro hk
    by_contra hne
    exact halone k hne ((hq k).symm.trans (ConnectedComponents.coe_eq_coe'.2 hk))
  · rintro rfl
    exact ConnectedComponents.coe_eq_coe'.1 (hq k)

end FarFloer.TupleLoops

end
