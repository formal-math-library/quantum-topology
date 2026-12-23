/-
Tests for invariants of type `k`.
-/
import Canon.Clasper.TypeInvariant
import Canon.Clasper.Vassiliev.Sanity
import Canon.Lemmas.Vassiliev.LinkingInvariant

/-!
# Tests for invariants of type `k`

An additive map is of type `k` exactly when its alternating sums over the resolutions of the
singular links with `k + 1` double points vanish.  The invariants of type `k` form a subgroup,
growing with `k`, and they take the same value on `V_k`-equivalent links; conversely links on
which all of them agree are `V_k`-equivalent.  The constant invariant is of every type; the
linking number of two circles in Euclidean `3`-space is of type `1` and not of type `0`; the
Vassiliev invariants of order at most `k` of closed links are the invariants of type `k`.
-/

namespace Clasper

open scoped Manifold ContDiff
open Set Module

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M} {G : Type*} [AddCommGroup G]

namespace Link

/-! ### The condition on each homotopy class and on singular links -/

/-- An additive map is of type `k` exactly when it vanishes on `J_{k+1}(γ₀)` for every link
`γ₀`: the term `J_{k+1}` of the filtration on the formal sums of all classes is the sum of
these. -/
theorem isTypeInvariant_iff_forall (o : Manifold.Orientation I M) (k : ℕ)
    (f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G) :
    IsTypeInvariant o k f ↔
      ∀ γ₀ : Link I M P c, ∀ x ∈ vassilievFiltration o γ₀ (k + 1), f x = 0 := by
  constructor
  · intro h γ₀ x hx
    exact h x (AddSubgroup.mem_iSup_of_mem γ₀ hx)
  · intro h x hx
    have hle : (⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ (k + 1)) ≤ f.ker :=
      iSup_le fun γ₀ x hx => h γ₀ x hx
    exact hle hx

/-- **The condition of Vassiliev.**  An additive map `f` is of type `k` exactly when, for every
singular link with `k + 1` double points, given with its resolutions `R ε` as an unfolding, the
alternating sum of the values of `f` on the `2 ^ (k + 1)` resolutions is zero. -/
theorem isTypeInvariant_iff_sum_resolutions (o : Manifold.Orientation I M) (k : ℕ)
    (f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G) :
    IsTypeInvariant o k f ↔
      ∀ (F : (Fin (k + 1) → ℝ) → CurveParam a c → M) (A B : Fin (k + 1) → CurveParam a c)
        (R : (Fin (k + 1) → Bool) → Link I M P c), vassilievFiltration.IsUnfolding o F A B →
        (∀ ε, (R ε).curves = F fun l => if ε l then 1 else -1) →
        ∑ ε : Fin (k + 1) → Bool, (∏ l, if ε l then (1 : ℤ) else -1) •
          f (FreeAbelianGroup.of (Quot.mk _ (R ε))) = 0 := by
  rw [isTypeInvariant_iff_forall]
  constructor
  · intro h F A B R hF hR
    have hmem : ∑ ε : Fin (k + 1) → Bool, (∏ l, if ε l then (1 : ℤ) else -1) •
        FreeAbelianGroup.of (Quot.mk _ (R ε)) ∈
          vassilievFiltration o (R fun _ => true) (k + 1) := by
      refine AddSubgroup.subset_closure ⟨F, A, B, R, hF, ?_, hR, rfl⟩
      rw [hR]
      exact hF.curveHomotopic _
    have h0 := h _ _ hmem
    rwa [map_sum, Finset.sum_congr rfl fun ε _ => map_zsmul f _ _] at h0
  · intro h γ₀
    have hle : vassilievFiltration o γ₀ (k + 1) ≤ f.ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro x ⟨F, A, B, R, hF, -, hR, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum,
        Finset.sum_congr rfl fun ε _ => map_zsmul f _ _]
      exact h F A B R hF hR
    exact fun x hx => hle hx

/-- The case `k = 0`: an invariant of type `0` takes the same value on the two resolutions of
a singular link with one double point, so it does not see a crossing change. -/
theorem IsTypeInvariant.eq_of_isUnfolding {o : Manifold.Orientation I M}
    {f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G}
    (hf : IsTypeInvariant o 0 f) {F : (Fin 1 → ℝ) → CurveParam a c → M}
    {A B : Fin 1 → CurveParam a c} (h : vassilievFiltration.IsUnfolding o F A B)
    {γ γ' : Link I M P c} (hγ : γ.curves = F fun _ => 1) (hγ' : γ'.curves = F fun _ => -1) :
    f (FreeAbelianGroup.of (Quot.mk _ γ)) = f (FreeAbelianGroup.of (Quot.mk _ γ')) := by
  have h0 := (isTypeInvariant_iff_forall o 0 f).1 hf γ _ (sub_mem_vassilievFiltration_one h hγ hγ')
  rwa [map_sub, sub_eq_zero] at h0

/-! ### The ascending filtration -/

/-- The zero map is of every type. -/
theorem isTypeInvariant_zero_hom (o : Manifold.Orientation I M) (k : ℕ) :
    IsTypeInvariant o k
      (0 : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G) :=
  fun _ _ => rfl

/-- The sum of two invariants of type `k` is of type `k`. -/
theorem IsTypeInvariant.add {o : Manifold.Orientation I M}
    {f g : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G}
    (hf : IsTypeInvariant o k f) (hg : IsTypeInvariant o k g) : IsTypeInvariant o k (f + g) :=
  fun x hx => by rw [AddMonoidHom.add_apply, hf x hx, hg x hx, add_zero]

/-- The negative of an invariant of type `k` is of type `k`: the invariants of type `k` form a
subgroup of the group of all invariants. -/
theorem IsTypeInvariant.neg {o : Manifold.Orientation I M}
    {f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G}
    (hf : IsTypeInvariant o k f) : IsTypeInvariant o k (-f) :=
  fun x hx => by rw [AddMonoidHom.neg_apply, hf x hx, neg_zero]

/-- An invariant of type `k` followed by a homomorphism of the groups of values is of
type `k`. -/
theorem IsTypeInvariant.comp {o : Manifold.Orientation I M}
    {f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G}
    (hf : IsTypeInvariant o k f) {G' : Type*} [AddCommGroup G'] (g : G →+ G') :
    IsTypeInvariant o k (g.comp f) :=
  fun x hx => by rw [AddMonoidHom.comp_apply, hf x hx, map_zero]

/-- The subgroups of the invariants of type `k` grow with `k`: an invariant of type `k` is of
type `l` for every `l ≥ k`.  This is the ascending filtration dual to the Vassiliev–Goussarov
filtration. -/
theorem IsTypeInvariant.mono {o : Manifold.Orientation I M}
    {f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G} {l : ℕ}
    (hf : IsTypeInvariant o k f) (hkl : k ≤ l) : IsTypeInvariant o l f := by
  rw [isTypeInvariant_iff_forall] at hf ⊢
  intro γ₀ x hx
  exact hf γ₀ x (antitone_nat_of_succ_le (fun n => vassilievFiltration_succ_le o γ₀ n)
    (Nat.succ_le_succ hkl) hx)

/-- The invariants of type `k` on the links homotopic to a base link `γ₀`, as in the body of the
source: an invariant of type `k` vanishes on `J_{k+1}(γ₀)`. -/
theorem IsTypeInvariant.eq_zero_of_mem {o : Manifold.Orientation I M}
    {f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G}
    (hf : IsTypeInvariant o k f) (γ₀ : Link I M P c)
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : x ∈ vassilievFiltration o γ₀ (k + 1)) : f x = 0 :=
  (isTypeInvariant_iff_forall o k f).1 hf γ₀ x hx

/-- If the manifold is not of dimension three there are no singular links with double points,
and every additive map is of every type. -/
theorem isTypeInvariant_of_finrank_ne (o : Manifold.Orientation I M) (k : ℕ)
    (f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G)
    (hdim : finrank ℝ E ≠ 3) : IsTypeInvariant o k f := by
  rw [isTypeInvariant_iff_forall]
  intro γ₀ x hx
  rw [vassilievFiltration_succ_eq_bot o γ₀ k hdim, AddSubgroup.mem_bot] at hx
  rw [hx, map_zero]

/-! ### `V_k`-equivalence -/

/-- Invariants of type `k` take the same value on `V_k`-equivalent links. -/
theorem IsTypeInvariant.eq_of_vEquivalent {o : Manifold.Orientation I M}
    {f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G}
    (hf : IsTypeInvariant o k f) {γ γ' : Link I M P c} (h : VEquivalent o k γ γ') :
    f (FreeAbelianGroup.of (Quot.mk _ γ)) = f (FreeAbelianGroup.of (Quot.mk _ γ')) := by
  have h0 := hf.eq_zero_of_mem γ h
  rwa [map_sub, sub_eq_zero] at h0

open Classical in
/-- The part of a formal sum of classes of links that is made of the links homotopic to `γ`. -/
noncomputable def homotopyPart (γ : Link I M P c) :
    FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+
      FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) :=
  FreeAbelianGroup.lift fun q =>
    if ∃ γ₁ : Link I M P c, Quot.mk _ γ₁ = q ∧ CurveHomotopic γ₁.curves γ.curves then
      FreeAbelianGroup.of q
    else 0

omit [IsManifold I 1 M] in
/-- The class of a link homotopic to `γ` is its own part. -/
theorem homotopyPart_of {γ γ₁ : Link I M P c} (h : CurveHomotopic γ₁.curves γ.curves) :
    homotopyPart γ (FreeAbelianGroup.of (Quot.mk _ γ₁)) = FreeAbelianGroup.of (Quot.mk _ γ₁) := by
  rw [homotopyPart, FreeAbelianGroup.lift_apply_of, if_pos ⟨γ₁, rfl, h⟩]

omit [IsManifold I 1 M] in
/-- The class of a link that is not homotopic to `γ` has no part. -/
theorem homotopyPart_of_not {γ γ₁ : Link I M P c} (h : ¬ CurveHomotopic γ₁.curves γ.curves) :
    homotopyPart γ (FreeAbelianGroup.of (Quot.mk _ γ₁)) = 0 := by
  rw [homotopyPart, FreeAbelianGroup.lift_apply_of, if_neg]
  rintro ⟨γ₂, h2, h2γ⟩
  have heq : γ₁.Equivalent γ₂ := equivalent_equivalence.eqvGen_iff.1 (Quot.eq.1 h2.symm)
  exact h (heq.curveHomotopic.trans h2γ)

/-- **The filtration on all classes is the direct sum of the filtrations over the homotopy
classes.**  The part homotopic to `γ` of an element of the term `J_k` of the filtration on the
formal sums of all classes lies in `J_k(γ)`. -/
theorem homotopyPart_mem_vassilievFiltration (o : Manifold.Orientation I M) (γ : Link I M P c)
    (k : ℕ) {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : x ∈ ⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ k) :
    homotopyPart γ x ∈ vassilievFiltration o γ k := by
  have hle : (⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ k) ≤
      (vassilievFiltration o γ k).comap (homotopyPart γ) := by
    refine iSup_le fun γ₀ x hx => ?_
    rw [AddSubgroup.mem_comap]
    have hcl := vassilievFiltration_le_closure_curveHomotopic o γ₀ k hx
    by_cases h : CurveHomotopic γ₀.curves γ.curves
    · have hid : homotopyPart γ x = AddMonoidHom.id _ x := by
        refine AddMonoidHom.eqOn_closure ?_ hcl
        rintro y ⟨γ₁, h1, rfl⟩
        exact homotopyPart_of (h1.trans h)
      rw [hid, AddMonoidHom.id_apply, ← vassilievFiltration_congr o h]
      exact hx
    · have hz : homotopyPart γ x = (0 : _ →+ _) x := by
        refine AddMonoidHom.eqOn_closure ?_ hcl
        rintro y ⟨γ₁, h1, rfl⟩
        exact homotopyPart_of_not fun h2 => h (h1.symm.trans h2)
      rw [hz, AddMonoidHom.zero_apply]
      exact zero_mem _
  exact hle hx

/-- The difference of the classes of two links lies in the term `J_{k+1}` of the filtration on
the formal sums of all classes exactly when the links are `V_k`-equivalent, that is when it lies
in `J_{k+1}(γ)`. -/
theorem sub_mem_iSup_vassilievFiltration_iff (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
        ⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ (k + 1) ↔ VEquivalent o k γ γ' := by
  constructor
  · intro h
    have h1 := homotopyPart_mem_vassilievFiltration o γ (k + 1) h
    rw [map_sub, homotopyPart_of (equivalent_equivalence.refl γ).curveHomotopic] at h1
    by_cases hh : CurveHomotopic γ'.curves γ.curves
    · rwa [homotopyPart_of hh] at h1
    · rw [homotopyPart_of_not hh, sub_zero] at h1
      exact absurd h1 (of_notMem_vassilievFiltration_succ o γ γ k)
  · exact fun h => AddSubgroup.mem_iSup_of_mem γ h

/-- **Two links are `V_k`-equivalent exactly when no invariant of type `k` tells them apart**,
whatever its abelian group of values. -/
theorem vEquivalent_iff_forall_isTypeInvariant (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    VEquivalent o k γ γ' ↔ ∀ (G : Type uM) [AddCommGroup G]
      (f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G),
      IsTypeInvariant o k f →
        f (FreeAbelianGroup.of (Quot.mk _ γ)) = f (FreeAbelianGroup.of (Quot.mk _ γ')) := by
  constructor
  · intro h G _ f hf
    exact hf.eq_of_vEquivalent h
  · intro h
    have h1 := h _ (QuotientAddGroup.mk' (⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ (k + 1)))
      (fun x hx => (QuotientAddGroup.eq_zero_iff x).2 hx)
    exact (sub_mem_iSup_vassilievFiltration_iff o k γ γ').1 (QuotientAddGroup.eq_iff_sub_mem.1 h1)

/-! ### Examples -/

/-- The constant invariant with the value `1`, whose additive extension adds up the coefficients
of a formal sum of classes, is of every type. -/
theorem isTypeInvariant_lift_one (o : Manifold.Orientation I M) (k : ℕ) :
    IsTypeInvariant o k (FreeAbelianGroup.lift
      fun _ : Quot (Equivalent (I := I) (M := M) (P := P) (c := c)) => (1 : ℤ)) :=
  (isTypeInvariant_iff_forall o k _).2 fun γ₀ _ hx =>
    lift_one_eq_zero_of_mem_vassilievFiltration o γ₀ k hx

/-- For the links of two circles in Euclidean `3`-space the constant invariant with the
value `1` is of type `k` for every `k`, also for `k = 0`, although it does not vanish on the
class of any link. -/
theorem isTypeInvariant_lift_one_euclidean (k : ℕ) :
    IsTypeInvariant (Manifold.Orientation.euclidean 3) k (FreeAbelianGroup.lift
      fun _ : Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
        (P := fun e : Fin 0 × Bool => e.1.elim0) (c := 2)) => (1 : ℤ)) :=
  isTypeInvariant_lift_one _ k

/-- A Vassiliev invariant `v` of order at most `k` of closed links, in the sense of
`Knot.Link.IsVassilievOfOrderLE`, extended additively to the formal sums of classes of links
without arcs, is an invariant of type `k`. -/
theorem isTypeInvariant_lift_of_isVassilievOfOrderLE {o : Manifold.Orientation I M}
    {P : Fin 0 × Bool → M} {k : ℕ} {v : Knot.Link I M c → G}
    (hv : Knot.Link.IsVassilievOfOrderLE k v)
    {φ : Quot (Equivalent (I := I) (M := M) (P := P) (c := c)) → G}
    (hφ : ∀ γ : Link I M P c, φ (Quot.mk _ γ) = v γ.toLink) :
    IsTypeInvariant o k (FreeAbelianGroup.lift φ) :=
  (isTypeInvariant_iff_forall o k _).2 fun _ _ hx =>
    lift_eq_zero_of_mem_vassilievFiltration_of_isVassilievOfOrderLE (Nat.lt_succ_self k) hv hφ hx

/-- **Invariants of type `k` and Vassiliev invariants of order `k`.**  For closed links in
Euclidean `3`-space, a function `v` on links, with its additive extension to the formal sums of
classes, is an invariant of type `k` exactly when `v` is a Vassiliev invariant of order at most
`k` in the sense of `Knot.Link.IsVassilievOfOrderLE`. -/
theorem isTypeInvariant_lift_iff_isVassilievOfOrderLE
    {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} (k : ℕ)
    (v : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c → G)
    (φ : Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (P := P) (c := c)) → G)
    (hφ : ∀ γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c, φ (Quot.mk _ γ) = v γ.toLink) :
    IsTypeInvariant (Manifold.Orientation.euclidean 3) k (FreeAbelianGroup.lift φ) ↔
      Knot.Link.IsVassilievOfOrderLE k v := by
  refine ⟨fun h => ?_, fun hv => isTypeInvariant_lift_of_isVassilievOfOrderLE hv hφ⟩
  have hv : ∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c,
      v L = φ (Quot.mk _ (Link.ofLink L)) := fun L => by rw [hφ, toLink_ofLink]
  refine (Knot.Link.isVassilievOfOrderLE_iff_forall_pos k _).2
    ⟨fun L L' hL => ?_, fun m K F T hm hF hpos hT => ?_⟩
  · rw [hv, hv, Quot.sound
      (equivalent_of_isotopic_toLink (γ := Link.ofLink L) (γ' := Link.ofLink L') hL)]
  · have hmem : ∑ ε : Fin m → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        FreeAbelianGroup.of (Quot.mk Equivalent (Link.ofLink (P := P) (T ε))) ∈
          vassilievFiltration (Manifold.Orientation.euclidean 3)
            (Link.ofLink (P := P) (T fun _ => true)) m := by
      rw [vassilievFiltration_euclidean_eq_closure]
      exact AddSubgroup.subset_closure ⟨K, fun ε => Link.ofLink (T ε), ⟨F, hF, hpos, hT⟩, rfl⟩
    have h0 := h.eq_zero_of_mem _ (antitone_nat_of_succ_le
      (fun n => vassilievFiltration_succ_le _ _ n) (Nat.succ_le_of_lt hm) hmem)
    rw [map_sum] at h0
    simpa only [map_zsmul, FreeAbelianGroup.lift_apply_of, ← hv] using h0

/-- The linking number of the two components of a link of two circles in Euclidean `3`-space,
extended additively to the formal sums of classes of such links. -/
noncomputable def linkingHom :
    FreeAbelianGroup (Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (P := fun e : Fin 0 × Bool => e.1.elim0) (c := 2))) →+ ℤ :=
  FreeAbelianGroup.lift (Quot.lift (fun γ => γ.toLink.linkingNumber 0 1) fun _ _ h =>
    (Knot.Link.isVassilievOfOrderLE_one_linkingNumber 0 1).1 _ _ h.isotopic_toLink)

/-- The value of `linkingHom` on the class of a link is the linking number of its two
components. -/
theorem linkingHom_of (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (fun e : Fin 0 × Bool => e.1.elim0) 2) :
    linkingHom (FreeAbelianGroup.of (Quot.mk _ γ)) = γ.toLink.linkingNumber 0 1 := by
  rw [linkingHom, FreeAbelianGroup.lift_apply_of]

/-- **The linking number is an invariant of type `1`.** -/
theorem isTypeInvariant_one_linkingHom :
    IsTypeInvariant (Manifold.Orientation.euclidean 3) 1 linkingHom :=
  isTypeInvariant_lift_of_isVassilievOfOrderLE
    (Knot.Link.isVassilievOfOrderLE_one_linkingNumber 0 1) fun _ => rfl

/-- The two circles `t ↦ (cos t, sin t, 0)` and `t ↦ (3 + cos t, 0, sin t)` of Euclidean
`3`-space, which lie apart. -/
noncomputable def circlesApart :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2 :=
  Link.ofLink (Vassiliev.crossingResolution fun _ => true)

/-- The two circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)` of Euclidean
`3`-space, which form the Hopf link. -/
noncomputable def hopfCircles :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2 :=
  Link.ofLink (Vassiliev.crossingResolution fun _ => false)

/-- The components of `circlesApart` and of `hopfCircles`. -/
theorem circlesApart_hopfCircles_toFun (t : ℝ) :
    circlesApart.toFun 0 t = !₂[Real.cos t, Real.sin t, 0] ∧
      circlesApart.toFun 1 t = !₂[3 + Real.cos t, 0, Real.sin t] ∧
      hopfCircles.toFun 0 t = !₂[Real.cos t, Real.sin t, 0] ∧
      hopfCircles.toFun 1 t = !₂[1 + Real.cos t, 0, Real.sin t] :=
  ⟨crossingResolution_true_zero t, crossingResolution_true_one t, crossingResolution_false_zero t,
    crossingResolution_false_one t⟩

/-- A value: the two circles lying apart and the Hopf link are the two resolutions of two
circles meeting in a point, so the difference of their classes is an element of `J_1`.  On it
the linking number takes the value `1`. -/
theorem linkingHom_circlesApart_sub_hopfCircles :
    FreeAbelianGroup.of (Quot.mk _ circlesApart) - FreeAbelianGroup.of (Quot.mk _ hopfCircles) ∈
        vassilievFiltration (Manifold.Orientation.euclidean 3) circlesApart 1 ∧
      linkingHom (FreeAbelianGroup.of (Quot.mk _ circlesApart) -
        FreeAbelianGroup.of (Quot.mk _ hopfCircles)) = 1 := by
  have hU := vassilievFiltration.isUnfolding_of_singularLink
    (Manifold.Orientation.euclidean 3) Vassiliev.isUnfolding_crossingFamily fun u l hl =>
      (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2
        (tripleProduct_crossingFamilyPi_pos u l hl)
  refine ⟨sub_mem_vassilievFiltration_one hU ?_ ?_, ?_⟩
  · funext x
    rcases x with p | p
    · exact p.1.elim0
    · rfl
  · funext x
    rcases x with p | p
    · exact p.1.elim0
    · rfl
  · rw [map_sub, linkingHom_of, linkingHom_of]
    exact linkingNumber_crossingResolution_sub

/-- **The linking number is not an invariant of type `0`**: it does not vanish on `J_1`, since
it tells the two circles lying apart from the Hopf link. -/
theorem not_isTypeInvariant_zero_linkingHom :
    ¬ IsTypeInvariant (Manifold.Orientation.euclidean 3) 0 linkingHom := by
  intro h
  have h1 := h.eq_zero_of_mem _ linkingHom_circlesApart_sub_hopfCircles.1
  rw [linkingHom_circlesApart_sub_hopfCircles.2] at h1
  exact one_ne_zero h1

end Link

end Clasper
