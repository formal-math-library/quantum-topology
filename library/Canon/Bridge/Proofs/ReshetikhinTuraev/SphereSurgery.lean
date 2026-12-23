/-
The Reshetikhin–Turaev value of a surgery on a pair of points.
-/
import Canon.Bridge.Proofs.Manifold.GluingCollapse
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitSum
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.MultiplicativeValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SurgeryValue

/-!
# Surgery on a pair of points multiplies the value by `D`

If a closed oriented three-manifold loses two discs and the two spheres so made are glued, two
components become one or one component gets a summand `S¹ × S²`.  In both cases the multiplicative
Reshetikhin–Turaev value is multiplied by the square root `D` of the dimension.

## Main results

* `Canon.Modular.isMultiplicativeReshetikhinTuraevValue_of_isGlued`
-/

noncomputable section

open Set Metric Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Modular

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)] {d : k}

open IsMultiplicativeReshetikhinTuraevValue

/-- The number of a presenting link is the value. -/
private theorem isValue_linkValue (hd : d ^ 2 = sphericalDim k C) {L : SpatialFramedLink}
    {N : ClosedOrientedManifold 3} (h : L.IsSurgeryPresentation N.orientation) :
    IsReshetikhinTuraevValue k C d N.orientation (linkValue k C d L) := by
  obtain ⟨e, he⟩ := L.exists_isNumberedDiagram
  exact ⟨hd, L, _, e, he.isComponentLabelled, h, he.representsFramed,
    linkValue_eq d he.isComponentLabelled he.representsFramed⟩

/-- Values agree along oriented homeomorphisms, so multiplicative values are unique. -/
private theorem value_unique {M : ClosedOrientedManifold 3} {x x' : k}
    (h : IsMultiplicativeReshetikhinTuraevValue k C d M x)
    (h' : IsMultiplicativeReshetikhinTuraevValue k C d M x') : x = x' :=
  have := Fintype.ofFinite (SimpleClass C)
  h.unique (fun _ _ _ _ e hy hy' => isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic e hy hy')
    h'

private theorem value_exists_connected (hd : d ^ 2 = sphericalDim k C)
    (M : ClosedOrientedManifold 3) (hM : ConnectedSpace M.carrier) :
    ∃ y, IsReshetikhinTuraevValue k C d M.orientation y :=
  have := Fintype.ofFinite (SimpleClass C)
  exists_isReshetikhinTuraevValue M.carrier M.orientation hd

private theorem value_exists (hd : d ^ 2 = sphericalDim k C) (M : ClosedOrientedManifold 3) :
    ∃ x, IsMultiplicativeReshetikhinTuraevValue k C d M x :=
  have := Fintype.ofFinite (SimpleClass C)
  exists_of_connected hd (fun Y _ =>
    let ⟨y, hy⟩ := exists_isReshetikhinTuraevValue Y.carrier Y.orientation hd
    ⟨Y, y, .refl _, hy⟩) M

variable {M : ClosedOrientedManifold 3}

private theorem val_preserving {U : TopologicalSpace.Opens M.carrier} :
    IsTopologicallyOrientationPreserving (M.orientation.restrict U) M.orientation
      (Subtype.val : U → M.carrier) :=
  isTopologicallyOrientationPreserving_of_mdifferentiable
    ((U.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞)).mdifferentiable (by simp))
    (M.orientation.isOrientationPreserving_restrict U)

/-- A disc inside an open part is a disc of the part, with the orientation that it had. -/
private theorem disc_part {U : TopologicalSpace.Opens M.carrier} {g : E3 → U}
    (hg : IsOpenEmbedding fun v => (g v : M.carrier)) :
    IsOpenEmbedding g ∧
      (IsTopologicallyOrientationPreserving (standardOrientation 3) M.orientation
          (fun v => (g v : M.carrier)) →
        IsTopologicallyOrientationPreserving (standardOrientation 3)
          (M.orientation.restrict U) g) ∧
      (IsTopologicallyOrientationPreserving (standardOrientation 3) (-M.orientation)
          (fun v => (g v : M.carrier)) →
        IsTopologicallyOrientationPreserving (standardOrientation 3)
          (-(M.orientation.restrict U)) g) := by
  classical
  have hgc : Continuous g := IsEmbedding.subtypeVal.continuous_iff.2 hg.continuous
  let r : M.carrier → U := fun x => if h : x ∈ U then ⟨x, h⟩ else g 0
  have hr : ∀ y : U, r y = y := fun y => dif_pos y.2
  have hrc : ContinuousOn r U := continuousOn_iff_continuous_domRestrict.2
    (continuous_id.congr fun y => (hr y).symm)
  have hri : InjOn r U := fun a ha b hb e => by
    rw [hr ⟨a, ha⟩, hr ⟨b, hb⟩] at e
    exact congrArg Subtype.val e
  have hrat : ∀ y : U, IsTopologicallyOrientationPreservingAt M.orientation
      (M.orientation.restrict U) r y := fun y => by
    refine (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ y)
      continuous_subtype_val.continuousOn Subtype.val_injective.injOn U.isOpen y.2 hrc hri
      (val_preserving.at y)).1 ?_
    rw [show r ∘ (Subtype.val : U → M.carrier) = id from funext hr]
    exact (isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (isOrientationPreserving_id _)).at y
  refine ⟨IsOpenEmbedding.of_comp g U.isOpen.isOpenEmbedding_subtypeVal hg, fun ho => ?_,
    fun ho => ?_⟩
  all_goals
    refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨hgc, fun v => ?_⟩
    rw [show g = r ∘ fun v => (g v : M.carrier) from funext fun v => (hr (g v)).symm]
    refine (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
      hg.continuous.continuousOn hg.injective.injOn U.isOpen (g v).2 hrc hri (ho.at v)).2 ?_
  · exact hrat _
  · exact (hrat _).neg

variable {ι : Type} [Finite ι] {D : SphereGluingData Unit Unit}

/-- Data whose pieces make up the manifold, glued into one piece and one piece left alone, give
the manifold glued from the whole. -/
private theorem of_pieces {D₁ : SphereGluingData ι Unit} {S : Set ι} {a₀ : ι} (ha₀ : a₀ ∉ S)
    (huniq : ∀ a, a ∉ S → a = a₀)
    (u : D₁.Parts → (D.part ()).carrier) (hub : Bijective u)
    (huo : ∀ a, IsTopologicallyOrientationPreserving (D₁.part a).orientation
      (D.part ()).orientation fun y => u ⟨a, y⟩)
    (hdisc : ∀ b v, u (D₁.discIn () b v) = D.disc () b v)
    {N₁ : ClosedOrientedManifold 3} {q : ι → Option {a // a ∉ S}}
    {f : ∀ a, (D₁.part a).carrier → ((q a).elim N₁ fun a => D₁.part a.1).carrier}
    (hf : D₁.IsGluedBy (fun c : Option {a // a ∉ S} => c.elim N₁ fun a => D₁.part a.1) q f)
    {N : ClosedOrientedManifold 3} (hN : D.IsGlued N) {y z : k}
    (hy : IsReshetikhinTuraevValue k C d N₁.orientation y)
    (hz : IsMultiplicativeReshetikhinTuraevValue k C d (D₁.part a₀) z) :
    IsMultiplicativeReshetikhinTuraevValue k C d N (y * z) := by
  let E : D₁.Parts ≃ₜ (D.part ()).carrier :=
    (continuous_sigma fun a => (huo a).1 : Continuous u).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective u hub)
  let W : Option {a // a ∉ S} → ClosedOrientedManifold 3 := fun c =>
    c.elim N₁ fun a => D₁.part a.1
  let P := N₁.disjointUnion (D₁.part a₀)
  let t : ∀ c, (W c).carrier → P.carrier
    | none => fun x => Sum.inl x
    | some a => fun x => Sum.inr ((huniq a.1 a.2) ▸ x)
  have hopt : ∀ c : Option {a // a ∉ S}, c = none ∨ c = some ⟨a₀, ha₀⟩ := fun
    | none => .inl rfl
    | some a => .inr (congrArg some (Subtype.ext (huniq a.1 a.2)))
  have hto : ∀ c, IsTopologicallyOrientationPreserving (W c).orientation P.orientation (t c) := by
    intro c
    rcases hopt c with rfl | rfl
    · exact isTopologicallyOrientationPreserving_inl_comp_iff.2
        (isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
          (isOrientationPreserving_id _))
    · exact isTopologicallyOrientationPreserving_inr_comp_iff.2
        (isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
          (isOrientationPreserving_id _))
  have : CompactSpace (Σ c, (W c).carrier) := inferInstance
  have htb : Bijective fun p : Σ c, (W c).carrier => t p.1 p.2 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c, x⟩ ⟨c', x'⟩ e
      rcases hopt c with rfl | rfl <;> rcases hopt c' with rfl | rfl
      · exact congrArg (Sigma.mk _) (Sum.inl_injective e)
      · exact absurd e Sum.inl_ne_inr
      · exact absurd e Sum.inr_ne_inl
      · exact congrArg (Sigma.mk _) (Sum.inr_injective e)
    · rintro (x | x)
      exacts [⟨⟨none, x⟩, rfl⟩, ⟨⟨some ⟨a₀, ha₀⟩, x⟩, rfl⟩]
  let T : (Σ c, (W c).carrier) ≃ₜ P.carrier :=
    (continuous_sigma fun c => (hto c).1 :
      Continuous fun p : Σ c, (W c).carrier => t p.1 p.2).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ htb)
  have hP : D.IsGlued P := hf.collapse E huo (fun s b v _ => hdisc b v) T hto
  exact ((IsMultiplicativeReshetikhinTuraevValue.disjointUnion hy hz)
    ).of_areOrientedHomeomorphic (hP.areOrientedHomeomorphic hN)

/-- **Surgery on a pair of points.** Gluing a closed oriented manifold to itself along the
boundaries of two discs multiplies its multiplicative value by `D`. -/
theorem isMultiplicativeReshetikhinTuraevValue_of_isGlued (D : SphereGluingData Unit Unit)
    {N : ClosedOrientedManifold 3} (hN : D.IsGlued N) {x : k}
    (hx : IsMultiplicativeReshetikhinTuraevValue k C d (D.part ()) x) :
    IsMultiplicativeReshetikhinTuraevValue k C d N (d * x) := by
  classical
  have := Fintype.ofFinite (SimpleClass C)
  have hd := hx.1
  have hd0 : d ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C)
    (by rw [← hd, h0, zero_pow two_ne_zero])
  have hp := gaussSumInv_ne_zero (IsModularCategory.isUnit_sMatrix (k := k) (C := C))
  let M := D.part ()
  let g : Bool → E3 → M.carrier := fun b => D.disc () b
  have hg : ∀ b, IsOpenEmbedding (g b) := fun b => D.isOpenEmbedding () b
  have := ChartedSpace.locallyConnectedSpace E3 M.carrier
  let U : Bool → TopologicalSpace.Opens M.carrier := fun b =>
    ⟨connectedComponent (g b 0), isOpen_connectedComponent⟩
  have hUc : ∀ b, IsClosed (U b : Set M.carrier) := fun _ => isClosed_connectedComponent
  have hUconn : ∀ b, ConnectedSpace (U b) := fun _ =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hmem : ∀ b v, g b v ∈ U b := fun b v =>
    (isPreconnected_range (hg b).continuous).subset_connectedComponent (mem_range_self 0)
      (mem_range_self v)
  have hpart : ∀ (V W : TopologicalSpace.Opens M.carrier) (hV : IsClosed (V : Set M.carrier))
      (hW : IsClosed (W : Set M.carrier)), IsCompl (V : Set M.carrier) W → ∀ {y z : k},
      IsReshetikhinTuraevValue k C d (M.part V hV).orientation y →
      IsMultiplicativeReshetikhinTuraevValue k C d (M.part W hW) z →
      IsMultiplicativeReshetikhinTuraevValue k C d M (y * z) := by
    intro V W hV hW hc y z hy hz
    obtain ⟨e, -, he⟩ := M.exists_diffeomorph_parts hV hW hc
    exact (IsMultiplicativeReshetikhinTuraevValue.disjointUnion hy hz).of_areOrientedHomeomorphic
      ⟨e.toHomeomorph,
        isTopologicallyOrientationPreserving_of_mdifferentiable (e.mdifferentiable (by simp)) he⟩
  by_cases hsame : g false 0 ∈ U true
  · -- both discs in one component
    let V := U true
    let R : TopologicalSpace.Opens M.carrier := ⟨(V : Set M.carrier)ᶜ, (hUc true).isOpen_compl⟩
    have hR : IsClosed (R : Set M.carrier) := V.isOpen.isClosed_compl
    have hUeq : (U false : Set M.carrier) = V := (connectedComponent_eq hsame).symm
    have hmem' : ∀ b v, g b v ∈ V := fun
      | true, v => hmem true v
      | false, v => hUeq.subset (hmem false v)
    let h : Bool → E3 → V := fun b v => ⟨g b v, hmem' b v⟩
    have hh := fun b => disc_part (M := M) (U := V) (g := h b) (hg b)
    have hinj : ∀ a c v v', v ∈ closedBall (0 : E3) 1 → v' ∈ closedBall (0 : E3) 1 →
        h a v = h c v' → a = c := fun a c v v' hv hv' e =>
      (SphereGluingData.eq_of_discIn_eq (D := D) (s := ()) (s' := ()) (b := a) (b' := c)
        (mem_closedBall_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hv')
        (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) ())
          (congrArg Subtype.val e))).2.1
    let D₁ : SphereGluingData Bool Unit :=
      { part := fun | true => M.part V (hUc true) | false => M.part R hR
        piece := fun _ _ => true
        disc := fun _ b => h b
        isOpenEmbedding := fun _ b => (hh b).1
        orientation_true := fun _ => (hh true).2.1 (D.orientation_true ())
        orientation_false := fun _ => (hh false).2.2 (D.orientation_false ())
        disjoint := fun a c hac => disjoint_left.2 fun p hp hp' => by
          obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hp
          obtain ⟨_, ⟨v', hv', rfl⟩, e⟩ := hp'
          exact hac (Prod.ext rfl (hinj _ _ _ _ hv hv' (eq_of_heq (Sigma.mk.inj e).2).symm)) }
    obtain ⟨y, hy⟩ := value_exists_connected (k := k) (C := C) hd (M.part V (hUc true))
      (hUconn true)
    obtain ⟨z, hz⟩ := value_exists (k := k) (C := C) hd (M.part R hR)
    obtain rfl : x = y * z := value_unique hx (hpart V R (hUc true) hR isCompl_compl hy hz)
    obtain ⟨-, L, m, dg, hdl, hL, hrep, rfl⟩ := hy
    let DU : SphereGluingData Unit Unit :=
      { part := fun _ => M.part V (hUc true)
        piece := fun _ _ => ()
        disc := fun _ b => h b
        isOpenEmbedding := fun _ b => (hh b).1
        orientation_true := fun _ => (hh true).2.1 (D.orientation_true ())
        orientation_false := fun _ => (hh false).2.2 (D.orientation_false ())
        disjoint := fun a c hac => disjoint_left.2 fun p hp hp' => by
          obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hp
          obtain ⟨_, ⟨v', hv', rfl⟩, e⟩ := hp'
          exact hac (Prod.ext rfl (hinj _ _ _ _ hv hv' (eq_of_heq (Sigma.mk.inj e).2).symm)) }
    obtain ⟨L', hL', N₁, hN₁, hpres⟩ := SphereGluingData.exists_isGlued_self_one
      Smoothing.handleStraightens_zero DU hL (AreOrientedHomeomorphic.refl _)
    obtain ⟨q, f, -, -, hf⟩ := hN₁.extend (D := D₁) (φ := fun _ : Unit => true)
      (injective_of_subsingleton _) (fun _ => Homeomorph.refl _)
      (fun _ => isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
        (isOrientationPreserving_id _)) (fun _ _ _ _ => rfl)
    let inc : ∀ a, (D₁.part a).carrier → M.carrier := fun
      | true => Subtype.val
      | false => Subtype.val
    let u : D₁.Parts → M.carrier := fun p => inc p.1 p.2
    have hub : Bijective u := by
      refine ⟨?_, fun p => ?_⟩
      · rintro ⟨_ | _, p⟩ ⟨_ | _, p'⟩ (e : p.1 = p'.1)
        · exact congrArg (Sigma.mk false) (Subtype.ext e)
        · exact absurd p'.2 (show p'.1 ∉ V from e ▸ p.2)
        · exact absurd p.2 (show p.1 ∉ V from e.symm ▸ p'.2)
        · exact congrArg (Sigma.mk true) (Subtype.ext e)
      · by_cases hp : p ∈ V
        exacts [⟨⟨true, ⟨p, hp⟩⟩, rfl⟩, ⟨⟨false, ⟨p, hp⟩⟩, rfl⟩]
    have hv := of_pieces (d := d) (D := D) (a₀ := false) (by simp)
      (fun a ha => by cases a <;> simp_all) u hub
      (fun a => by cases a <;> exact val_preserving) (fun b v => rfl) hf hN
      (isValue_linkValue hd hpres) hz
    rw [linkValue_splitUnion_flatUnknot d hd hd0 hp hL', linkValue_eq d hdl hrep] at hv
    rwa [← mul_assoc]
  · -- the discs in two components
    have hdis : Disjoint (U true : Set M.carrier) (U false) :=
      connectedComponent_disjoint fun e => hsame (e.symm.subset mem_connectedComponent)
    let R : TopologicalSpace.Opens M.carrier :=
      ⟨((U true : Set M.carrier) ∪ U false)ᶜ, ((hUc true).union (hUc false)).isOpen_compl⟩
    have hR : IsClosed (R : Set M.carrier) :=
      ((U true).isOpen.union (U false).isOpen).isClosed_compl
    let h : ∀ b, E3 → U b := fun b v => ⟨g b v, hmem b v⟩
    have hh := fun b => disc_part (M := M) (U := U b) (g := h b) (hg b)
    let D₂ : SphereGluingData (Option Bool) Unit :=
      { part := fun | some b => M.part (U b) (hUc b) | none => M.part R hR
        piece := fun _ b => some b
        disc := fun _ b => h b
        isOpenEmbedding := fun _ b => (hh b).1
        orientation_true := fun _ => (hh true).2.1 (D.orientation_true ())
        orientation_false := fun _ => (hh false).2.2 (D.orientation_false ())
        disjoint := fun a c hac => disjoint_left.2 fun p ⟨_, _, hp⟩ ⟨_, _, hp'⟩ =>
          hac (Prod.ext rfl (Option.some.inj (congrArg Sigma.fst (hp.trans hp'.symm)))) }
    choose y hy using fun b =>
      value_exists_connected (k := k) (C := C) hd (M.part (U b) (hUc b)) (hUconn b)
    obtain ⟨z, hz⟩ := value_exists (k := k) (C := C) hd (M.part R hR)
    have hx' : x = y true * (y false * z) := by
      let t : (U true) ⊕ (U false) ⊕ R → M.carrier :=
        Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      have htb : Bijective t := by
        refine ⟨Subtype.val_injective.sumElim
          (Subtype.val_injective.sumElim Subtype.val_injective fun p r e => ?_) fun p r => ?_,
          fun p => ?_⟩
        · exact r.2 (.inr (e ▸ p.2))
        · rcases r with r | r <;> intro e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
          exacts [hdis.le_bot ⟨p.2, (e ▸ r.2 : p.1 ∈ _)⟩, r.2 (.inl (e ▸ p.2))]
        · by_cases hp : p ∈ U true
          · exact ⟨.inl ⟨p, hp⟩, rfl⟩
          by_cases hp' : p ∈ U false
          · exact ⟨.inr (.inl ⟨p, hp'⟩), rfl⟩
          exact ⟨.inr (.inr ⟨p, fun h => h.elim hp hp'⟩), rfl⟩
      have htp : IsTopologicallyOrientationPreserving ((M.part (U true) (hUc true)).disjointUnion
          ((M.part (U false) (hUc false)).disjointUnion (M.part R hR))).orientation
          M.orientation t :=
        isTopologicallyOrientationPreserving_sum_iff.2 ⟨val_preserving,
          isTopologicallyOrientationPreserving_sum_iff.2 ⟨val_preserving, val_preserving⟩⟩
      have hm : ∀ {Y Z : ClosedOrientedManifold 3} {a b : k},
          IsMultiplicativeReshetikhinTuraevValue k C d Z b →
          IsReshetikhinTuraevValue k C d Y.orientation a →
          IsMultiplicativeReshetikhinTuraevValue k C d (Y.disjointUnion Z) (a * b) :=
        fun hb ha => IsMultiplicativeReshetikhinTuraevValue.disjointUnion ha hb
      let P := (M.part (U true) (hUc true)).disjointUnion
        ((M.part (U false) (hUc false)).disjointUnion (M.part R hR))
      have hPc : CompactSpace P.carrier := P.compactSpace
      exact value_unique hx ((hm (hm hz (hy false)) (hy true)).of_areOrientedHomeomorphic
        ⟨(htp.1 : Continuous t).homeoOfEquivCompactToT2 (X := P.carrier)
          (f := Equiv.ofBijective t htb), htp⟩)
    obtain ⟨-, A, ma, da, hda, hA, hra, hya⟩ := hy true
    obtain ⟨-, B, mb, db, hdb, hB, hrb, hyb⟩ := hy false
    obtain ⟨L, hsplit⟩ := A.exists_isSplitUnion B
    obtain ⟨N₁, hpres, q, f, -, -, hf⟩ := SphereGluingData.exists_isGluedBy_of_isSplitUnion
      Smoothing.handleStraightens_zero (D := D₂)
      (show (some true : Option Bool) ≠ some false by simp) hsplit hA hB
      (AreOrientedHomeomorphic.refl _) (AreOrientedHomeomorphic.refl _)
    let inc : ∀ a, (D₂.part a).carrier → M.carrier := fun
      | some _ => Subtype.val
      | none => Subtype.val
    let u : D₂.Parts → M.carrier := fun p => inc p.1 p.2
    have hub : Bijective u := by
      refine ⟨?_, fun p => ?_⟩
      · rintro ⟨_ | a, p⟩ ⟨_ | b, p'⟩ (e : p.1 = p'.1)
        · exact congrArg (Sigma.mk none) (Subtype.ext e)
        · exact absurd (by cases b; exacts [Or.inr p'.2, Or.inl p'.2])
            (show p'.1 ∉ (U true : Set M.carrier) ∪ U false from e ▸ p.2)
        · exact absurd (by cases a; exacts [Or.inr p.2, Or.inl p.2])
            (show p.1 ∉ (U true : Set M.carrier) ∪ U false from e.symm ▸ p'.2)
        · obtain rfl : a = b := by
            cases a <;> cases b <;> first
              | rfl
              | exact (Set.disjoint_left.1 hdis p.2 (e ▸ p'.2)).elim
              | exact (Set.disjoint_left.1 hdis p'.2 (e.symm ▸ p.2)).elim
          exact congrArg (Sigma.mk (some a)) (Subtype.ext e)
      · by_cases hp : p ∈ U true
        · exact ⟨⟨some true, ⟨p, hp⟩⟩, rfl⟩
        by_cases hp' : p ∈ U false
        · exact ⟨⟨some false, ⟨p, hp'⟩⟩, rfl⟩
        exact ⟨⟨none, ⟨p, fun h => h.elim hp hp'⟩⟩, rfl⟩
    have hv := of_pieces (d := d) (D := D) (a₀ := none)
      (by rintro ⟨_, h⟩; exact Option.some_ne_none _ h)
      (fun a ha => by cases a with | none => rfl | some b => exact absurd ⟨b, rfl⟩ ha) u hub
      (fun a => by cases a <;> exact val_preserving) (fun b v => rfl) hf hN
      (isValue_linkValue hd hpres) hz
    rw [linkValue_splitUnion d hp hsplit, linkValue_eq d hda hra, linkValue_eq d hdb hrb,
      ← hya, ← hyb] at hv
    rw [hx']
    convert hv using 1
    ring

end Modular

end Canon
