import Canon.Lemmas.DerivedGeometry.DGModule.CellPushout
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# Cell pushouts over short exact sequences

Let a map of semifree modules `L ⟶ K` be an inclusion of cells, `L ⟶ M` a map to an acyclic module
and `P` the pushout.  If `L` and `K` are quasi-isomorphic to the first two terms of a short exact
sequence of dg modules, compatibly with the first map, then a map from `P` to the third term that
extends the composite on `K` and vanishes on `M` is a quasi-isomorphism.

## Main results

* `DerivedGeometry.DGModule.quasiIsomorphisms_of_shortExact`: the five lemma on elements;
* `DerivedGeometry.SemifreeModule.exists_cellPushout_desc`: maps out of a cell pushout;
* `DerivedGeometry.SemifreeModule.quasiIsomorphisms_cellPushout`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

namespace DGModule

variable {X K W P A' B' C' : DGModule A}

/-- A five lemma: a glued module `P` of `K` and an acyclic `W` along `X` maps by a
quasi-isomorphism to the quotient of `B'` by `A'`, if `X` and `K` do so to `A'` and `B'`. -/
theorem quasiIsomorphisms_of_shortExact {i : X ⟶ K} {w : X ⟶ W} {s : K ⟶ P} {t : W ⟶ P}
    (hw : w ≫ t = i ≫ s) (hi : Function.Injective i.toLinearMap)
    (ht : Function.Injective t.toLinearMap)
    (hdec : ∀ n, ∀ p ∈ P.deg n, ∃ ω ∈ W.deg n, ∃ x ∈ K.deg n,
      t.toLinearMap ω + s.toLinearMap x = p)
    (hker : ∀ n, ∀ x ∈ K.deg n, ∀ ω, t.toLinearMap ω = s.toLinearMap x →
      ∃ y ∈ X.deg n, i.toLinearMap y = x)
    (hW : ∀ n, W.cycles n ≤ W.boundaries n)
    {a : X ⟶ A'} {e : K ⟶ B'} {f : A' ⟶ B'} {g : B' ⟶ C'} {φ : P ⟶ C'}
    (ha : quasiIsomorphisms A a) (he : quasiIsomorphisms A e)
    (hf : Function.Injective f.toLinearMap)
    (hfg : f ≫ g = 0) (hg : ∀ n, ∀ z ∈ C'.deg n, ∃ y ∈ B'.deg n, g.toLinearMap y = z)
    (hex : ∀ n, ∀ y ∈ B'.deg n, g.toLinearMap y = 0 → ∃ x ∈ A'.deg n, f.toLinearMap x = y)
    (hia : i ≫ e = a ≫ f) (hs : s ≫ φ = e ≫ g) (hφ : t ≫ φ = 0) :
    quasiIsomorphisms A φ := by
  have hfg' : ∀ x, g.toLinearMap (f.toLinearMap x) = 0 := fun x =>
    congrArg (fun m : A' ⟶ C' => m.toLinearMap x) hfg
  have hia' : ∀ x, e.toLinearMap (i.toLinearMap x) = f.toLinearMap (a.toLinearMap x) := fun x =>
    congrArg (fun m : X ⟶ B' => m.toLinearMap x) hia
  have hs' : ∀ x, φ.toLinearMap (s.toLinearMap x) = g.toLinearMap (e.toLinearMap x) := fun x =>
    congrArg (fun m : K ⟶ C' => m.toLinearMap x) hs
  have hφ' : ∀ x, φ.toLinearMap (t.toLinearMap x) = 0 := fun x =>
    congrArg (fun m : W ⟶ C' => m.toLinearMap x) hφ
  have hw' : ∀ x, t.toLinearMap (w.toLinearMap x) = s.toLinearMap (i.toLinearMap x) := fun x =>
    congrArg (fun m : X ⟶ P => m.toLinearMap x) hw
  intro n
  constructor
  · rintro z ⟨hzdeg, hzd⟩
    obtain ⟨y, hy, rfl⟩ := hg n z hzdeg
    obtain ⟨u, hu, huy⟩ := hex (n - 1) (B'.d y) (B'.d_mem hy) ((g.map_d y).trans hzd)
    have hud : A'.d u = 0 := hf (by rw [f.map_d, huy, B'.d_d, map_zero])
    obtain ⟨x, hx, v, hv, hvx⟩ := (ha (n - 1)).1 u ⟨hu, hud⟩
    rw [sub_add_cancel] at hv
    have hy' : y + f.toLinearMap v ∈ B'.deg n := add_mem hy (f.map_mem hv)
    have hd : B'.d (y + f.toLinearMap v) = e.toLinearMap (i.toLinearMap x) := by
      rw [map_add, ← huy, ← f.map_d, hvx, hia', map_sub, add_sub_cancel]
    obtain ⟨c, hc, hcx⟩ := (he (n - 1)).2 _ (map_mem_cycles i hx)
      ⟨y + f.toLinearMap v, by rwa [sub_add_cancel], hd⟩
    rw [sub_add_cancel] at hc
    obtain ⟨c', hc', η, hη, hηc⟩ := (he n).1 (y + f.toLinearMap v - e.toLinearMap c)
      (AddSubgroup.mem_inf.2 ⟨sub_mem hy' (e.map_mem hc), by
        show B'.d _ = 0
        rw [map_sub, hd, ← e.map_d, hcx, sub_self]⟩)
    obtain ⟨ω, hω, hωx⟩ := hW (n - 1) (map_mem_cycles w hx)
    rw [sub_add_cancel] at hω
    refine ⟨s.toLinearMap (c + c') - t.toLinearMap ω,
      AddSubgroup.mem_inf.2 ⟨sub_mem (s.map_mem (add_mem hc hc'.1)) (t.map_mem hω), ?_⟩, g.toLinearMap η,
      g.map_mem hη, ?_⟩
    · show P.d _ = 0
      have hcd : K.d c' = 0 := hc'.2
      rw [map_sub, ← s.map_d, ← t.map_d, map_add, hcx, hcd, add_zero, hωx, hw', sub_self]
    · rw [← g.map_d, hηc, map_sub φ.toLinearMap, hs', hφ', sub_zero, map_add e.toLinearMap,
        map_add g.toLinearMap, map_sub g.toLinearMap, map_sub g.toLinearMap,
        map_add g.toLinearMap, hfg']
      abel
  · rintro p ⟨hp, hpd⟩ ⟨ζ, hζ, hζp⟩
    obtain ⟨ω, hω, c, hc, rfl⟩ := hdec n p hp
    rw [map_add, hφ', zero_add, hs'] at hζp
    obtain ⟨x, hx, hxc⟩ := hker (n - 1) (K.d c) (K.d_mem hc) (-W.d ω) (by
      rw [map_neg, t.map_d, s.map_d]
      exact neg_eq_of_add_eq_zero_right ((map_add P.d _ _).symm.trans hpd))
    have hxd : X.d x = 0 := hi (by rw [i.map_d, hxc, K.d_d, map_zero])
    obtain ⟨η, hη, rfl⟩ := hg (n + 1) ζ hζ
    rw [← g.map_d] at hζp
    have hηdeg : B'.d η ∈ B'.deg n := by simpa using B'.d_mem hη
    obtain ⟨u, hu, huc⟩ := hex n (e.toLinearMap c - B'.d η)
      (sub_mem (e.map_mem hc) hηdeg) (by rw [map_sub, hζp, sub_self])
    have hdu : A'.d u = a.toLinearMap x := hf (by
      rw [f.map_d, huc, map_sub, B'.d_d, sub_zero, ← e.map_d, ← hxc, hia'])
    obtain ⟨x', hx', hxx'⟩ := (ha (n - 1)).2 x ⟨hx, hxd⟩ ⟨u, by rwa [sub_add_cancel], hdu⟩
    rw [sub_add_cancel] at hx'
    obtain ⟨x'', hx'', v, hv, hvu⟩ := (ha n).1 (u - a.toLinearMap x')
      (AddSubgroup.mem_inf.2 ⟨sub_mem hu (a.map_mem hx'), by
        show A'.d _ = 0
        rw [map_sub, hdu, ← a.map_d, hxx', sub_self]⟩)
    have hx''d : X.d x'' = 0 := hx''.2
    obtain ⟨c', hc', hcc'⟩ := (he n).2 (c - i.toLinearMap x' - i.toLinearMap x'')
      (AddSubgroup.mem_inf.2 ⟨sub_mem (sub_mem hc (i.map_mem hx')) (i.map_mem hx''.1), by
        show K.d _ = 0
        rw [map_sub, map_sub, ← i.map_d, ← i.map_d, hxx', hxc, sub_self, hx''d, map_zero,
          sub_zero]⟩)
      ⟨η - f.toLinearMap v, sub_mem hη (f.map_mem hv), by
        rw [map_sub B'.d, ← f.map_d, hvu, map_sub f.toLinearMap, map_sub f.toLinearMap, huc,
          map_sub e.toLinearMap, map_sub e.toLinearMap, hia', hia']
        abel⟩
    have hω' : ω + w.toLinearMap x' + w.toLinearMap x'' ∈ W.cycles n :=
      (AddSubgroup.mem_inf.2 ⟨add_mem (add_mem hω (w.map_mem hx')) (w.map_mem hx''.1), by
        show W.d _ = 0
        refine ht ?_
        rw [map_add W.d, map_add W.d, ← w.map_d x', hxx', ← w.map_d x'', hx''d, map_zero,
          add_zero, map_add, hw', hxc, t.map_d, s.map_d, map_zero]
        exact (map_add P.d _ _).symm.trans hpd⟩)
    obtain ⟨ω', hω'', hωω'⟩ := hW n hω'
    refine ⟨t.toLinearMap ω' + s.toLinearMap c', add_mem (t.map_mem hω'') (s.map_mem hc'), ?_⟩
    rw [map_add P.d, ← t.map_d, ← s.map_d, hωω', hcc', map_add t.toLinearMap,
      map_add t.toLinearMap, map_sub s.toLinearMap, map_sub s.toLinearMap, hw', hw']
    abel

end DGModule

namespace SemifreeModule

variable {L K M : SemifreeModule A} {h : L.basis → K.basis} {hinj : Function.Injective h}
  {hdeg : ∀ i, K.degree (h i) = L.degree i}
  {hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i)}
  {f : L.toDGModule ⟶ M.toDGModule}

theorem cellPushoutInl_apply (x : M.basis →₀ A.carrier) :
    (cellPushoutInl h hinj hdeg hδ f).toLinearMap x = Finsupp.mapDomain Sum.inl x :=
  mapBasis_apply (M := M) (M' := cellPushout h hinj hdeg hδ f) _ _ _ x

/-- The part outside `M` of the image of a combination of generators of `K`. -/
theorem cellPushoutInr_apply_inr (x : K.basis →₀ A.carrier)
    (p : {q : K.basis // q ∉ Set.range h}) :
    (show CellPushoutBasis h f →₀ A.carrier from
      (cellPushoutInr h hinj hdeg hδ f).toLinearMap x) (Sum.inr p) = x p.1 := by
  classical
  show Finsupp.linearCombination A.carrier (cellPushoutValue h f) x (Sum.inr p) = x p.1
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single p.1]
  · rw [cellPushoutValue_of_notMem h f p, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro q _ hq
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _
      (by_contra fun hne => hq (cellPushoutValue_inr_eq_zero h hinj f q p hne))
  · intro hp
    rw [Finsupp.notMem_support_iff.1 hp, zero_smul]
    rfl

/-- Maps out of `M` and `K` that agree on `L` give a map out of the cell pushout. -/
theorem exists_cellPushout_desc {N : DGModule A} (u : M.toDGModule ⟶ N) (v : K.toDGModule ⟶ N)
    (huv : f ≫ u = mapBasis h hdeg hδ ≫ v) :
    ∃ m : (cellPushout h hinj hdeg hδ f).toDGModule ⟶ N,
      cellPushoutInl h hinj hdeg hδ f ≫ m = u ∧ cellPushoutInr h hinj hdeg hδ f ≫ m = v := by
  let P := cellPushout h hinj hdeg hδ f
  let val : CellPushoutBasis h f → N.carrier :=
    Sum.elim (fun j => u.toLinearMap (M.gen j).val) fun q => v.toLinearMap (K.gen q.1).val
  have hl : ∀ x : M.basis →₀ A.carrier,
      Finsupp.linearCombination A.carrier val (Finsupp.mapDomain Sum.inl x) = u.toLinearMap x :=
    fun x => (Finsupp.linearCombination_mapDomain _ _ x).trans (M.apply_eq_extend u x).symm
  have hv : ∀ q : K.basis, Finsupp.linearCombination A.carrier val (cellPushoutValue h f q) =
      v.toLinearMap (K.gen q).val := by
    intro q
    by_cases hq : q ∈ Set.range h
    · obtain ⟨i, rfl⟩ := hq
      rw [cellPushoutValue_map h hinj, ← mapBasis_gen h hdeg hδ i]
      exact (hl _).trans (congrArg (fun t : L.toDGModule ⟶ N => t.toLinearMap (L.gen i).val) huv)
    · rw [cellPushoutValue_of_notMem h f ⟨q, hq⟩, Finsupp.linearCombination_single, one_smul]
      rfl
  have hK : ∀ x : K.basis →₀ A.carrier, Finsupp.linearCombination A.carrier val
      (Finsupp.linearCombination A.carrier (cellPushoutValue h f) x) = v.toLinearMap x := by
    intro x
    rw [Finsupp.apply_linearCombination, K.apply_eq_extend v x]
    exact congrArg (fun g => Finsupp.linearCombination A.carrier g x) (funext hv)
  refine ⟨P.lift val ?_ ?_, M.hom_ext fun j => ?_, K.hom_ext fun q => ?_⟩
  · rintro (j | q)
    exacts [u.map_mem (M.gen_mem j), v.map_mem (K.gen_mem q.1)]
  · rintro (j | q)
    · exact (M.d_apply_gen u j).trans ((hl _).trans (M.apply_eq_extend u _)).symm
    · exact (K.d_apply_gen v q.1).trans ((hK _).trans (K.apply_eq_extend v _)).symm
  · rw [DGModule.comp_apply, cellPushoutInl_gen]
    exact P.lift_gen _ _ _ (Sum.inl j : CellPushoutBasis h f)
  · rw [DGModule.comp_apply]
    exact (congrArg _ (K.lift_gen _ _ _ q)).trans (hv q)

/-- A cell pushout of an acyclic module maps by a quasi-isomorphism to the third term of a short
exact sequence. -/
theorem quasiIsomorphisms_cellPushout (hM : ∀ n, M.toDGModule.cycles n ≤ M.toDGModule.boundaries n)
    {A' B' C' : DGModule A} {a : L.toDGModule ⟶ A'} {e : K.toDGModule ⟶ B'} {f' : A' ⟶ B'}
    {g' : B' ⟶ C'} {φ : (cellPushout h hinj hdeg hδ f).toDGModule ⟶ C'}
    (ha : DGModule.quasiIsomorphisms A a) (he : DGModule.quasiIsomorphisms A e)
    (hf : Function.Injective f'.toLinearMap) (hfg : f' ≫ g' = 0)
    (hg : ∀ n, ∀ z ∈ C'.deg n, ∃ y ∈ B'.deg n, g'.toLinearMap y = z)
    (hex : ∀ n, ∀ y ∈ B'.deg n, g'.toLinearMap y = 0 → ∃ x ∈ A'.deg n, f'.toLinearMap x = y)
    (hia : mapBasis h hdeg hδ ≫ e = a ≫ f')
    (hs : cellPushoutInr h hinj hdeg hδ f ≫ φ = e ≫ g')
    (hφ : cellPushoutInl h hinj hdeg hδ f ≫ φ = 0) :
    DGModule.quasiIsomorphisms A φ := by
  classical
  let P := cellPushout h hinj hdeg hδ f
  refine DGModule.quasiIsomorphisms_of_shortExact (cellPushout_w h hinj hdeg hδ f)
    (fun x y hxy => Finsupp.mapDomain_injective hinj
      ((mapBasis_apply h hdeg hδ x).symm.trans (hxy.trans (mapBasis_apply h hdeg hδ y))))
    (fun x y hxy => Finsupp.mapDomain_injective Sum.inl_injective
      ((cellPushoutInl_apply x).symm.trans (hxy.trans (cellPushoutInl_apply y))))
    (fun n p hp => ?_) (fun n x hx ω hω => ?_) hM ha he hf hfg hg hex hia hs hφ
  · let p' : CellPushoutBasis h f →₀ A.carrier := p
    have hp' : ∀ b, p' b ∈ A.deg (n - cellPushoutDegree h f b) := hp
    let ω := p'.comapDomain Sum.inl Sum.inl_injective.injOn
    let y := p'.comapDomain Sum.inr Sum.inr_injective.injOn
    let x : K.basis →₀ A.carrier := Finsupp.mapDomain Subtype.val y
    have hxv : ∀ q : {q : K.basis // q ∉ Set.range h}, x q.1 = p' (Sum.inr q) := fun q =>
      Finsupp.mapDomain_apply Subtype.val_injective y q
    have hsx : (cellPushoutInr h hinj hdeg hδ f).toLinearMap x =
        (Finsupp.mapDomain Sum.inr y : CellPushoutBasis h f →₀ A.carrier) := by
      show Finsupp.linearCombination A.carrier (cellPushoutValue h f)
        (Finsupp.mapDomain Subtype.val y) = _
      rw [Finsupp.linearCombination_mapDomain]
      refine (congrArg (fun g => Finsupp.linearCombination A.carrier g y)
        (funext fun q => cellPushoutValue_of_notMem h f q)).trans ?_
      induction y using Finsupp.induction_linear with
      | zero => rw [map_zero, Finsupp.mapDomain_zero]
      | add y y' hy hy' => rw [map_add, hy, hy', Finsupp.mapDomain_add]
      | single q r =>
        rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.mapDomain_single]
    refine ⟨ω, fun j => hp' (Sum.inl j), x, fun q => ?_, ?_⟩
    · by_cases hq : q ∈ Set.range h
      · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q', e'⟩ => q'.2 (e' ▸ hq)]
        exact zero_mem _
      · rw [hxv ⟨q, hq⟩]
        exact hp' (Sum.inr ⟨q, hq⟩)
    · rw [cellPushoutInl_apply, hsx]
      refine Finsupp.ext fun b => (Finsupp.add_apply _ _ b).trans ?_
      rcases b with j | q
      · exact (congrArg₂ (· + ·) (Finsupp.mapDomain_apply Sum.inl_injective ω j)
          (Finsupp.mapDomain_of_notMem_range y (Sum.inl j : CellPushoutBasis h f)
            (by simp))).trans (add_zero _)
      · exact (congrArg₂ (· + ·) (Finsupp.mapDomain_of_notMem_range ω
          (Sum.inr q : CellPushoutBasis h f) (by simp))
          (Finsupp.mapDomain_apply Sum.inr_injective y q)).trans (zero_add _)
  · let x' : K.basis →₀ A.carrier := x
    have hx' : ∀ q, q ∉ Set.range h → x' q = 0 := fun q hq => by
      rw [← cellPushoutInr_apply_inr (hinj := hinj) (hdeg := hdeg) (hδ := hδ) (f := f) x' ⟨q, hq⟩]
      refine (congrArg (fun z : CellPushoutBasis h f →₀ A.carrier => z (Sum.inr ⟨q, hq⟩))
        ((cellPushoutInl_apply ω).symm.trans hω).symm).trans ?_
      exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    refine ⟨x'.comapDomain h hinj.injOn, fun i => ?_, ?_⟩
    · rw [← hdeg i]
      exact hx (h i)
    · rw [mapBasis_apply]
      refine Finsupp.mapDomain_comapDomain h hinj x' fun q hq => ?_
      by_contra hq'
      exact Finsupp.mem_support_iff.1 hq (hx' q hq')

end SemifreeModule

end DerivedGeometry
