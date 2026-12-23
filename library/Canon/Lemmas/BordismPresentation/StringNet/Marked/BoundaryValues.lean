import Canon.Lemmas.BordismPresentation.StringNet.Marked.ClosedEquiv

/-!
# String nets on a surface with holes, with boundary values in the centre

A surface with holes is a closed surface without its marked points, and a string net on it with the
boundary value `V a` at the hole `a` is a combination of coloured graphs with an edge coloured `V a`
that leaves the marked point `a`, modulo the null combinations of discs. An object `Y a` of the
Drinfeld centre is a boundary value as well: it is the image, in the completion of the category of
nets on the annulus, of the projector on the object under `Y a` that lays loops around the annulus,
which cross the edge by the half-braiding. The string nets with the boundary values `Y a` are thus
those with the boundary values under them that these projectors fix.

This file constructs the projectors and proves Kirillov's Theorem 7.2: the string nets with boundary
values in the centre are the string nets of the extended surface.

## Main results

* `BordismPresentation.StringNets.exists_boundaryProjectors`: the projectors, and the isomorphism from
  the string nets that they fix to `StringNet.extendedClosedSpace`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open _root_.StringNet (extendedSpace extendedMk extendedLoops extendedPlaquette loopAt
  extendedCrossRelations extendedClosedSpace discSource boundaryWord)
open scoped Manifold

universe w s v u t

section Projectors

variable {k X H Q ι : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup H] [Module k H]
  [AddCommGroup Q] [Module k Q] {B : ι → Module.End k X}

/-- **Finitely many commuting projectors as one**: if a linear map does not see them, it does not see
their product. -/
theorem exists_fixing (hB : ∀ p, IsIdempotentElem (B p)) (hc : ∀ p q, Commute (B p) (B q))
    (T : X →ₗ[k] H) (W : Finset ι) (hT : ∀ p ∈ W, T ∘ₗ B p = T) :
    ∃ E : Module.End k X, T ∘ₗ E = T ∧ (∀ p ∈ W, B p * E = E) ∧
      (∀ A, (∀ p ∈ W, Commute A (B p)) → Commute A E) ∧
      ∀ x, (∀ p ∈ W, B p x = x) → E x = x := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨1, rfl, by simp, fun A _ => Commute.one_right A, fun x _ => rfl⟩
  | insert p W hp ih =>
    obtain ⟨E, hTE, hBE, hcE, hfE⟩ := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
    refine ⟨B p * E, ?_, fun q hq => ?_, fun A hA => ?_, fun x hx => ?_⟩
    · rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hT p (Finset.mem_insert_self p W), hTE]
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · rw [← mul_assoc, (hB q).eq]
      · rw [← mul_assoc, (hc q p).eq, mul_assoc, hBE q hq]
    · exact (hA p (Finset.mem_insert_self p W)).mul_right
        (hcE A fun q hq => hA q (Finset.mem_insert_of_mem hq))
    · rw [Module.End.mul_apply, hfE x fun q hq => hx q (Finset.mem_insert_of_mem hq),
        hx p (Finset.mem_insert_self p W)]

/-- **Some projectors after the others have been divided out**: if `T` is onto and divides out the
projectors in `W`, then the other projectors act on its target, and what they fix there is what all
projectors fix. -/
theorem bijective_fixed_of_comp {J : Type*} (m : J → ι) {W : Finset ι} (hm : ∀ p, p ∈ W ∨ p ∈ range m)
    (hB : ∀ p, IsIdempotentElem (B p)) (hc : ∀ p q, Commute (B p) (B q)) {T : X →ₗ[k] H}
    (hT : Function.Surjective T) {E : Module.End k X} (hTE : T ∘ₗ E = T)
    (hE : ∀ p ∈ W, B p * E = E) (hcE : ∀ j, Commute (B (m j)) E)
    (hfE : ∀ x, (∀ p ∈ W, B p x = x) → E x = x) {s : H →ₗ[k] X} (hs : s ∘ₗ T = E) {Z : X →ₗ[k] Q}
    (hZ : Function.Bijective (Z ∘ₗ (⨅ p, LinearMap.ker (B p - 1)).subtype)) {Θ : H →ₗ[k] Q}
    (hΘ : Θ ∘ₗ T = Z) :
    (∀ j, IsIdempotentElem (T ∘ₗ B (m j) ∘ₗ s : Module.End k H)) ∧
    (∀ i j, Commute (T ∘ₗ B (m i) ∘ₗ s : Module.End k H) (T ∘ₗ B (m j) ∘ₗ s)) ∧
    Function.Bijective
      (Θ ∘ₗ (⨅ j, LinearMap.ker ((T ∘ₗ B (m j) ∘ₗ s : Module.End k H) - 1)).subtype) := by
  have hsT : ∀ x, s (T x) = E x := LinearMap.congr_fun hs
  have hTE' : ∀ x, T (E x) = T x := LinearMap.congr_fun hTE
  have hTs : ∀ y, T (s y) = y := fun y => by
    obtain ⟨x, rfl⟩ := hT y
    rw [hsT, hTE']
  have hEs : ∀ y, E (s y) = s y := fun y => by rw [← hsT, hTs]
  have hinj : Function.Injective s := Function.LeftInverse.injective hTs
  have hsP : ∀ j y, s (T (B (m j) (s y))) = B (m j) (s y) := fun j y => by
    rw [hsT]
    exact (LinearMap.congr_fun (hcE j).eq.symm (s y)).trans (congrArg _ (hEs y))
  have hfix : ∀ y, y ∈ (⨅ j, LinearMap.ker ((T ∘ₗ B (m j) ∘ₗ s : Module.End k H) - 1)) ↔
      s y ∈ ⨅ p, LinearMap.ker (B p - 1) := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero, LinearMap.comp_apply]
    refine ⟨fun h p => ?_, fun h j => by rw [h, hTs]⟩
    rcases hm p with hp | ⟨j, rfl⟩
    · rw [← hEs y]
      exact LinearMap.congr_fun (hE p hp) (s y)
    · rw [← hsP, h]
  refine ⟨fun j => LinearMap.ext fun y => hinj ?_, fun i j => LinearMap.ext fun y => hinj ?_,
    fun y y' h => Subtype.ext (hinj ?_), fun q => ?_⟩
  · exact (hsP j _).trans ((congrArg _ (hsP j y)).trans
      ((LinearMap.congr_fun (hB (m j)).eq (s y)).trans (hsP j y).symm))
  · exact (hsP i _).trans ((congrArg _ (hsP j y)).trans
      ((LinearMap.congr_fun (hc (m i) (m j)).eq (s y)).trans
        ((congrArg _ (hsP i y)).symm.trans (hsP j _).symm)))
  · have hy : ∀ y, Θ y = Z (s y) := fun y => by rw [← hΘ, LinearMap.comp_apply, hTs]
    have := @hZ.1 ⟨s y, (hfix y).1 y.2⟩ ⟨s y', (hfix y').1 y'.2⟩
      ((hy y).symm.trans (Eq.trans h (hy y')))
    exact congrArg Subtype.val this
  · obtain ⟨x, rfl⟩ := hZ.2 q
    have hx : E x = x := hfE x fun p _ => by
      have := (Submodule.mem_iInf _).1 x.2 p
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    exact ⟨⟨T x, (hfix _).2 (by rw [hsT, hx]; exact x.2)⟩, LinearMap.congr_fun hΘ x⟩

end Projectors

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : _root_.StringNet.Orientation M)
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (Δ : CellDecomposition σ M base)

/-- **Kirillov's Theorem 7.2.**  Let a closed surface have a marked point for every disc `f` of a cell
decomposition with a colour `Y f` in the Drinfeld centre.  On the string nets of the surface without
the marked points, with the object under `Y f` as the boundary value at `f`, there is a projector for
every `f`: it lays a small loop around the marked point, which crosses the edge from it by the
half-braiding, coloured by the simple objects with their dimensions as weights, and divides by the sum
of the squares of the dimensions.  The string nets that all these projectors fix, those with the
boundary values `Y f`, are the string nets of the extended surface. -/
theorem exists_boundaryProjectors
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) :
    ∃ (P : {f | (Y f).isSome} → Module.End k (MarkedSpace k σ
          (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y)))
      (Θ : MarkedSpace k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
        (discColour Y) →ₗ[k] extendedClosedSpace k C M o base Y),
      (∀ f, IsIdempotentElem (P f)) ∧ (∀ f g, Commute (P f) (P g)) ∧
      (∀ f h time place τ q, IsLegSquare Δ f h time place τ q → ∀ G, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ L : SimpleClass C → MarkedGraph σ _ (markedArc Δ) (discColour Y),
          (∀ i, IsCrossLoop h τ r ((Y f).get f.2) i.out G.1.toGraphData (L i).1.toGraphData) →
          P f (markedMk k G) = (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
            ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • markedMk k (L i)) ∧
      (∀ (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
        (L : MarkedGraph σ _ (markedArc Δ) (discColour Y)),
        L.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ) →
          Θ (markedMk k L) =
            (extendedCrossRelations k C M o base.1 Y).mkQ (extendedMk k M o base.1 Y X ψ)) ∧
      Function.Bijective (Θ ∘ₗ (⨅ f, LinearMap.ker (P f - 1)).subtype) := by
  classical
  have hC : IsUnitCentral C :=
    isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have := Fintype.ofFinite V
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hD : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 := by
    have := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at this
  have hQ := finite_range Δ.point
  set P := range fun f : {f | (Y f).isSome} => markedArc Δ f 0 with hPdef
  have hPQ : P ⊆ range Δ.point := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (markedArc_zero Δ f).symm⟩
  have hP := hQ.subset hPQ
  have hv : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ P := mem_range_self
  have hvQ : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ range Δ.point := fun f => hPQ (hv f)
  have hR := markedRealise_bijective (o := o) (k := k) (Δ := Δ) hΦ hC
  set R := markedRealise (o := o) k Δ hΦ with hRdef
  set I := markedInclusion k σ (markedArc Δ) (discColour Y) hPQ with hIdef
  have hI : Function.Surjective I := markedInclusion_surjective hQ hPQ hv
  have hspan := _root_.StringNet.span_range_extendedMk (k := k) (M := M) (o := o) (base := base.1)
    (Y := Y)
  let G : (X : E → C) → (∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) →
      MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y) := fun X ψ =>
    ⟨(markedDualGraph Δ o X (discColour Y) (centreColour ψ) hΦ).ofSubset (subset_univ _),
      isMarkedGraph_markedDualData Δ o X _ _⟩
  have hG : ∀ X ψ, R (extendedMk k M o base.1 Y X ψ) = markedMk k (G X ψ) := fun X ψ =>
    markedRealise_mk Δ hΦ X ψ
  -- a small loop round an unmarked vertex
  have hround : ∀ p, (∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p) → ∀ A H,
      roundValue (markedClass k (range Δ.point) (markedArc Δ) (discColour Y)) (range Δ.point)
        (Δ.point p) A (H : MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y)).1 =
      R (extendedLoops k M o base.1 Y (loopAt p A)
        ((LinearEquiv.ofBijective R hR).symm (markedMk k H))) := fun p hp A H => by
    obtain ⟨φ, hφ⟩ := (isLocalIn_roundValue (isLocalIn_markedClass (k := k) (V := discColour Y)
      hQ hvQ) hC isOpen_univ hQ (subset_univ _) ⟨p, rfl⟩ A).exists_markedMap
      (v := markedArc Δ) (V := discColour Y)
    have key : φ ∘ₗ R = R ∘ₗ extendedLoops k M o base.1 Y (loopAt p A) := by
      refine LinearMap.ext_on hspan ?_
      rintro _ ⟨⟨X, ψ⟩, rfl⟩
      show φ (R (extendedMk k M o base.1 Y X ψ)) = _
      rw [hG, hφ]
      exact roundValue_markedDual hΦ hC hp _ X ψ rfl
    obtain ⟨x, hx⟩ := hR.2 (markedMk k H)
    rw [← hφ H, ← hx]
    exact (LinearMap.congr_fun key x).trans (congrArg (fun y => R (extendedLoops k M o base.1 Y
      (loopAt p A) y)) ((LinearEquiv.ofBijective R hR).symm_apply_apply x).symm)
  have hnot : ∀ p, (∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p) →
      Δ.point p ∈ range Δ.point \ P := fun p hp => ⟨⟨p, rfl⟩, by
    rintro ⟨f, hf⟩
    exact hp f (Δ.point_injective ((markedArc_zero Δ f).symm.trans hf))⟩
  let T := I ∘ₗ R
  have hT : ∀ p, (∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p) → ∀ A x,
      T (extendedLoops k M o base.1 Y (loopAt p A) x) =
        PivotalCategoryB.scalarDim k A • T x := fun p hp A x => by
    suffices h : T ∘ₗ extendedLoops k M o base.1 Y (loopAt p A) =
        PivotalCategoryB.scalarDim k A • T from LinearMap.congr_fun h x
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨⟨X, ψ⟩, rfl⟩
    have h := markedInclusion_roundValue (k := k) (V := discColour Y) hC hQ hPQ hv (hnot p hp) A
      (G X ψ)
    rw [hround p hp, ← hG] at h
    refine Eq.trans ?_ h
    exact congrArg (fun y => T (extendedLoops k M o base.1 Y (loopAt p A) y))
      ((LinearEquiv.ofBijective R hR).symm_apply_apply _).symm
  -- the projectors of the unmarked vertices
  let m : {f | (Y f).isSome} → V := fun f => M.vert (base.1 f)
  let W : Finset V := Finset.univ.filter fun p => p ∉ range m
  have hW : ∀ p ∈ W, ∀ f, m f ≠ p := fun p hp f hf => (Finset.mem_filter.1 hp).2 ⟨f, hf⟩
  have hsum : ∀ p x, extendedPlaquette k M o base.1 Y p x =
      (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
        ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          extendedLoops k M o base.1 Y (loopAt p i.out) x := fun p x => by
    rw [extendedPlaquette]
    simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply]
  have hTB : ∀ p ∈ W, T ∘ₗ extendedPlaquette k M o base.1 Y p = T := fun p hp =>
    LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, hsum, map_smul, map_sum]
      simp only [map_smul, hT p (hW p hp), smul_smul, ← sq]
      rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]
  have hcB := _root_.StringNet.commute_extendedPlaquette k (C := C) M o base.1 Y
  have hiB := _root_.StringNet.isIdempotentElem_extendedPlaquette k (C := C) M o base.1 Y base.2
  obtain ⟨A, hTA, hBA, hcA, hfA⟩ := exists_fixing hiB hcB T W hTB
  have hAl : ∀ p ∈ W, ∀ (i : SimpleClass C) x,
      A (extendedLoops k M o base.1 Y (loopAt p i.out) x) =
        PivotalCategoryB.scalarDim k i.out • A x := fun p hp i x => by
    have h : A * extendedPlaquette k M o base.1 Y p = A :=
      (hcA _ fun q _ => hcB p q).eq.symm.trans (hBA p hp)
    have h' := congrArg (A * ·) (_root_.StringNet.extendedPlaquette_mul_extendedLoops_loopAt k M o
      base.1 Y base.2 p i.out)
    rw [← mul_assoc, h, mul_smul_comm, h] at h'
    exact LinearMap.congr_fun h' x
  obtain ⟨s, hs⟩ := exists_comp_markedInclusion hC hQ hPQ hv
    (A ∘ₗ (LinearEquiv.ofBijective R hR).symm.toLinearMap) (by
      rintro _ ⟨⟨p, rfl⟩, hp⟩ i H
      have hp' : ∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p := fun f hf =>
        hp ⟨f, (markedArc_zero Δ f).trans (congrArg _ hf)⟩
      rw [hround p hp']
      exact (congrArg A ((LinearEquiv.ofBijective R hR).symm_apply_apply _)).trans
        (hAl p (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ⟨f, hf⟩ => hp' f hf⟩) i _))
  have hsT : s ∘ₗ T = A := LinearMap.ext fun x => (LinearMap.congr_fun hs (R x)).trans
    (congrArg A ((LinearEquiv.ofBijective R hR).symm_apply_apply x))
  -- the map to the string nets of the extended surface
  obtain ⟨Ψ, hΨ⟩ := exists_extendedClosedEquiv (k := k) (o := o) Δ hΦ hC
  let Θ := Ψ.symm.toLinearMap ∘ₗ Submodule.mkQ _
  have hΘ : ∀ X ψ (L : MarkedGraph σ P (markedArc Δ) (discColour Y)),
      L.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ) →
        Θ (markedMk k L) =
          (extendedCrossRelations k C M o base.1 Y).mkQ (extendedMk k M o base.1 Y X ψ) :=
    fun X ψ L hL => (congrArg Ψ.symm (hΨ X ψ L hL).symm).trans (Ψ.symm_apply_apply _)
  have hGT : ∀ X ψ, T (extendedMk k M o base.1 Y X ψ) =
      markedMk k ⟨(G X ψ).1, (G X ψ).2.mono hPQ⟩ := fun X ψ =>
    (congrArg I (hG X ψ)).trans (markedInclusion_markedMk hPQ (G X ψ))
  have hΘT : Θ ∘ₗ T = (extendedCrossRelations k C M o base.1 Y).mkQ := by
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨⟨X, ψ⟩, rfl⟩
    exact (congrArg Θ (hGT X ψ)).trans (hΘ X ψ _ rfl)
  obtain ⟨h1, h2, h3⟩ := bijective_fixed_of_comp m (W := W)
    (fun p => or_iff_not_imp_right.2 fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) hiB hcB
    (hI.comp hR.2) hTA hBA (fun f => hcA _ fun q _ => hcB _ q) hfA hsT
    (_root_.StringNet.bijective_mkQ_extendedCrossRelations_comp_subtype k o base.1 Y base.2) hΘT
  refine ⟨_, Θ, h1, h2, fun f h time place τ q hh H => ?_, hΘ, h3⟩
  -- the small loops round a marked point
  have hex : ∀ {Q : Set S}, Q.Finite → (∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ Q) →
      ∀ A (H : MarkedGraph σ Q (markedArc Δ) (discColour Y)),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ L : MarkedGraph σ Q (markedArc Δ) (discColour Y),
        IsCrossLoop h τ r ((Y f).get f.2) A H.1.toGraphData L.1.toGraphData :=
    fun {Q} hQ hvQ A H => exists_isCrossLoop hQ hh.disc
      (hh.centre.trans (markedArc_zero Δ f).symm) hh.leg_place.1 hh.leg_time.choose_spec
      (fun s hs => hh.leg s ⟨hs.1, by linarith [hs.2]⟩) (by simp [discColour]) A H
  have key : ∀ i : SimpleClass C, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ L : MarkedGraph σ P (markedArc Δ) (discColour Y),
        IsCrossLoop h τ r ((Y f).get f.2) i.out H.1.toGraphData L.1.toGraphData →
          LinearMap.id (R := k) (markedMk k L) =
            (T ∘ₗ extendedLoops k M o base.1 Y (loopAt (m f) i.out) ∘ₗ s) (markedMk k H) :=
    fun i => by
      refine eventually_crossLoop_of_span hP hv hh.disc (hh.centre.trans (markedArc_zero Δ f).symm)
        (hex hP hv i.out) LinearMap.id _ (W := range fun X : _root_.StringNet.ExtendedGraph C M o
          base.1 Y => ⟨(G X.1 X.2).1, (G X.1 X.2).2.mono hPQ⟩) ?_ ?_ H
      · rw [eq_top_iff, ← (LinearMap.range_eq_top (f := T)).2 (hI.comp hR.2),
          LinearMap.range_eq_map, ← hspan, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨⟨X, ψ⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨⟨X, ψ⟩, rfl⟩, (hGT X ψ).symm⟩
      · rintro _ ⟨⟨X, ψ⟩, rfl⟩
        first
          | filter_upwards [hex hQ hvQ i.out (G X ψ),
              markedMk_crossLoop (k := k) (o := o) hΦ hC hh i.out X ψ] with r ⟨L, hL⟩ h5
          | filter_upwards [hex hQ hvQ i.out (G X ψ),
              markedMk_crossLoop (k := k) (o := o) hΦ hC hh] with r ⟨L, hL⟩ h5
            replace h5 := h5 i.out X ψ
        refine ⟨⟨L.1, L.2.mono hPQ⟩, hL, ?_⟩
        have hl : Commute (extendedLoops k M o base.1 Y (loopAt (m f) i.out)) A :=
          hcA _ fun q hq => by
            unfold extendedPlaquette
            simp only [finsum_eq_sum_of_fintype]
            exact (Commute.sum_right _ _ _ fun j _ =>
              (_root_.StringNet.commute_extendedLoops_loopAt k M o base.1 Y (hW q hq f) _
                _).smul_right _).smul_right _
        have h6 : T (extendedLoops k M o base.1 Y (loopAt (m f) i.out)
            (s (T (extendedMk k M o base.1 Y X ψ)))) =
            T (extendedLoops k M o base.1 Y (loopAt (m f) i.out) (extendedMk k M o base.1 Y X ψ)) :=
          (congrArg (fun y => T (extendedLoops k M o base.1 Y (loopAt (m f) i.out) y))
            (LinearMap.congr_fun hsT _)).trans ((congrArg T (LinearMap.congr_fun hl.eq _)).trans
              (LinearMap.congr_fun hTA _))
        refine Eq.trans ?_ (h6.symm.trans (congrArg (fun y => T (extendedLoops k M o base.1 Y
          (loopAt (m f) i.out) (s y))) (hGT X ψ)))
        exact (markedInclusion_markedMk hPQ L).symm.trans (congrArg I (h5 L hL))
  filter_upwards [eventually_all.2 key] with r hr L hL
  simp only [finsum_eq_sum_of_fintype]
  refine (congrArg T (hsum (m f) (s (markedMk k H)))).trans ?_
  rw [map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
    (congrArg _ (hr i (L i) (hL i)).symm))

end BordismPresentation.StringNets
