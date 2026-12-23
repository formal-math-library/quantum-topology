import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.TwistedHalfSmash
import Canon.Lemmas.Spectrum.LevelProduct

/-!
# Operations that are continuous on the product of the levels

The maps `T ⋉ X^(n) → Y` of `ComplementaryLemmas.SmashFamily` are continuous along compact Hausdorff spaces
over the product of the levels, those of `CoordinateFree.TwistedSmashPowerHom` on the product
itself. The two are the same for a compact Hausdorff space `T` if the products of the levels of `X`
are compactly generated, as they are for a spectrum over a universe with compactly generated weak
Hausdorff levels (`CoordinateFree.Spectrum.uCompactlyGeneratedSpace_pi`).

## Main definitions

* `ComplementaryLemmas.SmashFamily.toTwisted`, `ComplementaryLemmas.SmashFamily.ofTwisted`
-/

universe u v w

open CategoryTheory CoordinateFree FoundationalLemmas OnePoint Topology
open CoordinateFree.IndexingSet (imageLevel piLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

/-- A function on the product of a locally compact space and a compactly generated one is continuous
if it is so along the compact Hausdorff spaces over the second factor. -/
theorem continuous_prod_of_compHaus {Z P Y : Type*} [TopologicalSpace Z] [TopologicalSpace P]
    [TopologicalSpace Y] [LocallyCompactSpace Z] [UCompactlyGeneratedSpace.{w} P] {f : Z × P → Y}
    (hf : ∀ (K : CompHaus.{w}) (x : C(K, P)), Continuous fun q : Z × K => f (q.1, x q.2)) :
    Continuous f := by
  let F (p : P) : C(Z, Y) := ⟨fun z => f (z, p), (hf (CompHaus.of PUnit) (.const _ p)).comp
    (Continuous.prodMk_left PUnit.unit)⟩
  have hF : Continuous F := continuous_from_uCompactlyGeneratedSpace F fun K x =>
    ContinuousMap.continuous_of_continuous_uncurry _ ((hf K x).comp continuous_swap)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩).comp continuous_swap

/-- Let `F : A⁺ × Q → Y` be constant on the points `(∞, x)`. Along a proper map `j : B → A` and a
map `x : B → Q` with values in a compact set the values of `F` extend continuously to `B⁺`. -/
theorem continuous_elim_of_compact {A B Q Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Q] [TopologicalSpace Y] {F : OnePoint A × Q → Y} (hF : Continuous F) {y : Y}
    (hy : ∀ x, F (∞, x) = y) {j : B → A} (hj : Continuous j)
    (hj' : Filter.Tendsto j (Filter.coclosedCompact B) (Filter.coclosedCompact A)) {x : B → Q}
    (hx : Continuous x) {C : Set Q} (hC : IsCompact C) (hxC : ∀ b, x b ∈ C) :
    Continuous fun q : OnePoint B => q.elim y fun b => F (OnePoint.some (j b), x b) := by
  refine (OnePoint.continuous_iff _).2
    ⟨?_, hF.comp ((OnePoint.continuous_coe.comp hj).prodMk hx)⟩
  have h : Filter.Tendsto (fun b => OnePoint.some (j b)) (Filter.coclosedCompact B) (𝓝 ∞) :=
    Filter.tendsto_comap_iff.1 ((OnePoint.comap_coe_nhds_infty (X := A)).symm ▸ hj')
  refine (nhds_basis_opens y).tendsto_right_iff.2 fun O ⟨hyO, hO⟩ => ?_
  obtain ⟨u, v, hu, -, hu', hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := ∞)) hC
    (hO.preimage hF) fun ⟨q, c⟩ ⟨hq, _⟩ => by
      obtain rfl : q = ∞ := hq
      rwa [Set.mem_preimage, hy]
  exact (h.eventually (hu.mem_nhds (hu' rfl))).mono fun b hb => huv ⟨hb, hv (hxC b)⟩

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

attribute [local instance] FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace

section

variable {T : Type*} [TopologicalSpace T] {n : ℕ}
  (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
  (V : Fin n → (IndexingSet.univ : IndexingSet U)) (W : (IndexingSet.univ : IndexingSet U))

/-- The complements of the images of `V₁ ⊕ ⋯ ⊕ Vₙ` in `W` form a closed subspace of `T × W`. -/
theorem isClosed_complement [T2Space T] {K : Set T} (hK : IsCompact K) :
    IsClosed {p : T × W.1 | p.1 ∈ K ∧ (p.2 : U) ∈ (imageLevel (ξ p.1) V).1ᗮ} := by
  have : FiniteDimensional ℝ (piLevel V).1 := (piLevel V).2
  have e : {p : T × W.1 | p.1 ∈ K ∧ (p.2 : U) ∈ (imageLevel (ξ p.1) V).1ᗮ} = Prod.fst ⁻¹' K ∩
      ⋂ v : (piLevel V).1, {p : T × W.1 | inner ℝ (ξ p.1 v.1) (p.2 : U) = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Submodule.mem_orthogonal]
    refine and_congr_right fun _ => ⟨fun h v => h _ ⟨v, v.2, rfl⟩, ?_⟩
    rintro h _ ⟨v, hv, rfl⟩
    exact h ⟨v, hv⟩
  rw [e]
  refine (hK.isClosed.preimage continuous_fst).inter (isClosed_iInter fun v => isClosed_eq ?_
    continuous_const)
  exact Continuous.inner ((continuous_linearIsometrySpace_apply_norm (U' := U) (piLevel V).1).comp
    ((ξ.continuous.comp continuous_fst).prodMk (continuous_const (y := v))))
      (continuous_subtype_val.comp continuous_snd)

end

/-- The maps `T ⋉ X^(n) → Y` that are continuous on the products of levels are continuous along
compact Hausdorff spaces. -/
def SmashFamily.ofTwisted {X Y : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} {T : Type u}
    [TopologicalSpace T] [T2Space T] {n : ℕ}
    {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)} (g : TwistedSmashPowerHom ξ X Y) :
    SmashFamily ξ (fun _ => X) Y where
  map t V W hW := (g.hom t).map V W hW
  map_base t := (g.hom t).map_base
  map_structureMap t := (g.hom t).map_structureMap
  continuous_map P _ _ _ t V W hW x := by
    have : FiniteDimensional ℝ W.1 := W.2
    have hK : IsCompact (Set.range t) := isCompact_range t.continuous
    let A := {p : T × W.1 // p.1 ∈ Set.range t ∧ (p.2 : U) ∈ (imageLevel (ξ p.1) V).1ᗮ}
    let B := {p : P × W.1 // (p.2 : U) ∈ (imageLevel (ξ (t p.1)) V).1ᗮ}
    let j : B → A := fun p => ⟨(t p.1.1, p.1.2), ⟨p.1.1, rfl⟩, p.2⟩
    have hj : Continuous j := by fun_prop
    have hB : IsClosedEmbedding (Subtype.val : B → P × W.1) := by
      have := isClosed_complement (ξ.comp t) V W isCompact_univ
      simp only [Set.mem_univ, true_and] at this
      exact this.isClosedEmbedding_subtypeVal
    have hj' : Filter.Tendsto j (Filter.coclosedCompact B) (Filter.coclosedCompact A) := by
      rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
      refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs =>
        ⟨j ⁻¹' s, ?_, fun _ h => h⟩
      have h := hB.isCompact_preimage (isCompact_univ.prod (hs.image
        (continuous_snd.comp continuous_subtype_val)))
      exact h.of_isClosed_subset (hs.isClosed.preimage hj) fun b hb => ⟨trivial, _, hb, rfl⟩
    refine (continuous_elim_of_compact (g.continuous_thom _ hK V W fun _ ⟨p, hp⟩ => hp ▸ hW p)
      (fun _ => rfl) hj hj' (x.continuous.comp (continuous_fst.comp continuous_subtype_val))
      (isCompact_range x.continuous) fun b => ⟨_, rfl⟩).congr fun q => ?_
    induction q using OnePoint.rec with
    | infty => rfl
    | coe b => rfl

variable {X Y : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} {n : ℕ}
  [∀ V : Fin n → (IndexingSet.univ : IndexingSet U), UCompactlyGeneratedSpace.{u}
    (∀ i, X.space (V i))] {T : Type u} [TopologicalSpace T]
  {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)}

/-- The maps of levels are continuous on the product. -/
theorem SmashFamily.continuous_map_apply (θ : SmashFamily ξ (fun _ => X) Y) (t : T)
    (V : Fin n → (IndexingSet.univ : IndexingSet U)) (W : (IndexingSet.univ : IndexingSet U))
    (hW : W.1 = (imageLevel (ξ t) V).1) : Continuous (θ.map t V W hW) := by
  obtain rfl : W = imageLevel (ξ t) V := Subtype.ext hW
  refine continuous_from_uCompactlyGeneratedSpace _ fun K x => ?_
  have h := θ.continuous_map K (.const K t) V (imageLevel (ξ t) V) (fun _ => le_rfl) x
  have hj : Continuous fun k : K => (OnePoint.some ⟨(k, 0), Submodule.zero_mem _⟩ :
      OnePoint {p : K × (imageLevel (ξ t) V).1 //
        (p.2 : U) ∈ (imageLevel (ξ (ContinuousMap.const K t p.1)) V).1ᗮ}) :=
    OnePoint.continuous_coe.comp ((continuous_id.prodMk continuous_const).subtype_mk _)
  exact (h.comp hj).congr fun k => Y.structureMap_self _ _

/-- A map `T ⋉ X^(n) → Y` is continuous on the products of levels. -/
def SmashFamily.toTwisted [CompactSpace T] [T2Space T] (θ : SmashFamily ξ (fun _ => X) Y) :
    TwistedSmashPowerHom ξ X Y where
  hom t :=
    { map V W hW := ⟨θ.map t V W hW, θ.continuous_map_apply t V W hW⟩
      map_base := θ.map_base t
      map_structureMap := θ.map_structureMap t }
  continuous_thom K hK V W hKW := by
    have : FiniteDimensional ℝ W.1 := W.2
    have hc := isClosed_complement ξ V W hK
    have : LocallyCompactSpace {p : T × W.1 // p.1 ∈ K ∧ (p.2 : U) ∈ (imageLevel (ξ p.1) V).1ᗮ} :=
      hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
    refine continuous_prod_of_compHaus fun Q x => ?_
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    let e : {p : T × W.1 // p.1 ∈ K ∧ (p.2 : U) ∈ (imageLevel (ξ p.1) V).1ᗮ} × Q ≃ₜ
        {p : (K × Q) × W.1 // (p.2 : U) ∈ (imageLevel (ξ p.1.1) V).1ᗮ} :=
      { toFun z := ⟨((⟨z.1.1.1, z.1.2.1⟩, z.2), z.1.1.2), z.1.2.2⟩
        invFun z := (⟨(z.1.1.1, z.1.2), z.1.1.1.2, z.2⟩, z.1.1.2)
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ((θ.continuous_map (K × Q) ⟨fun p => p.1, by fun_prop⟩ V W (fun p => hKW p.1 p.1.2)
      (x.comp .snd)).comp ((OnePoint.join e).continuous.comp
        (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)))).congr fun q => ?_
    obtain ⟨z, q⟩ := q
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => rfl

end ComplementaryLemmas
