/-
Surgeries along flat models factor through one cobordism whose new handles are the leaves.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.LeafStep
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LeafData
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingLaws

/-!
# Factoring all the flat models at once

The steps which push one flat model after the other into copies of the standard pair give one
cobordism `R` below which all the surgeries take place.  It maps back off the cores of the leaves,
carrying the old arcs to those of the cobordism, and the meridian and the longitude of the arc of
the leaf at slot `i` of the model `v`, the handle `i + 1` of its pair, to the meridian and to the
parallel run backwards of the leaf.

## Main results

* `FiniteTypeFoundations.exists_leafFactor`.
-/

open Set Topology TopManifold Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}
  {J : Fin k → ℝ × ℂ → P.space.carrier}

/-- The cores of the leaves lie off the boundary. -/
theorem param_notMem_leafCore (x : modelSurface g f) (s : Fin k × Fin 3) :
    M.param x ∉ leafCore P J s := by
  rintro ⟨z, hz⟩
  exact P.map_notMem_range _ ⟨x, hz.symm⟩

/-- The meridian and the parallel of a leaf avoid all the cores. -/
theorem IsLeafModel.leafPoint_notMem_leafCore (hJ : IsLeafModel P J) (s s' : Fin k × Fin 3)
    (z : Circle) :
    leafPoint P J s (leafMeridianMap z) ∉ leafCore P J s' ∧
      leafPoint P J s (leafParallelMap z) ∉ leafCore P J s' := by
  constructor <;> rintro ⟨w, hw⟩
  · obtain ⟨-, e⟩ := (hJ.leafPoint_eq_iff (leafCoreMap_mem_leafDomain w)
      (leafMeridianMap_mem_leafDomain z)).1 hw
    exact (flatYChart_leafMeridianMap_mem 0 z).2 (mem_iUnion.2 ⟨0, w, congrArg _ e⟩)
  · obtain ⟨-, e⟩ := (hJ.leafPoint_eq_iff (leafCoreMap_mem_leafDomain w)
      (leafParallelMap_mem_leafDomain z)).1 hw
    exact (flatYChart_leafParallelMap_mem 0 z).2 (mem_iUnion.2 ⟨0, w, congrArg _ e⟩)

/-- The solid tori of some of the flat models are framed solid tori. -/
theorem IsLeafModel.isFramedTubes (hJ : IsLeafModel P J) (p : Finset (Fin k)) :
    haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    IsFramedTubes P.space.orientation fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2 := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have := M.isTopologicalManifold.t2Space
  have : T2Space P.space.carrier := P.isOrientedPiece.1.isEmbedding.t2Space
  exact isFramedTubes_of_isYGraphTubes (U := fun a : p => J a.1 '' flatYDomain)
    (fun a => exists_isYGraph_isSurgeryTube (hJ.injOn a.1) (hJ.contMDiffOn a.1)
      (hJ.preservesAt a.1))
    fun a b hab => hJ.disjoint fun e => hab (Subtype.ext e)

/-- The factorisation, into a bottom genus named `n`, with the classes in the complement of all
the cores. -/
theorem exists_leafFactor_all : ∀ (k : ℕ) {g f : ℕ} (M : Cobordism g f), M.IsLagrangian →
    ∀ (P : M.InteriorPiece) (J : Fin k → ℝ × ℂ → P.space.carrier), IsLeafModel P J →
    ∀ (n : ℕ) (hn : f + 3 * k = n),
    ∃ (R : Cobordism g n) (_ : R.IsLagrangian)
      (ι : C(R.carrier, {y : M.carrier // ∀ s, y ∉ leafCore P J s})),
      (∀ (p : Finset (Fin k)) (S : Cobordism g f),
        M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) S →
        (Quot.mk _ S : CobordismClass g f) = CobordismClass.comp (Quot.mk _ R)
          (cast (congrArg (LagrangianClass · f) hn) (idTensorPair pairE pairY f k p)).1) ∧
      (∀ x, (ι (R.top x)).1 = M.top x) ∧
      (∀ b : C(standardSurface f, {y : M.carrier // ∀ s, y ∉ leafCore P J s}),
        (∀ x, (b x).1 = M.bottom x) → ∀ (j : Fin f) (u : Fin n), (u : ℕ) = j →
          firstHomologyMap ι (firstHomologyMap R.bottom (loopClassInt (alphaLoop u))) =
              firstHomologyMap b (loopClassInt (alphaLoop j)) ∧
            firstHomologyMap ι (firstHomologyMap R.bottom (loopClassInt (betaLoop u))) =
              firstHomologyMap b (loopClassInt (betaLoop j))) ∧
      ∀ (v : Fin k) (i : Fin 3)
        (γm γp : C(Circle, {y : M.carrier // ∀ s, y ∉ leafCore P J s})),
        (∀ z, (γm z).1 = leafPoint P J (v, i) (leafMeridianMap z)) →
        (∀ z, (γp z).1 = leafPoint P J (v, i) (leafParallelMap z)) →
        ∀ u : Fin n, (u : ℕ) = f + (((i + 1 : Fin 3) : ℕ) + 3 * v) →
          firstHomologyMap ι (firstHomologyMap R.bottom (loopClassInt (alphaLoop u))) =
              circleClass γm ∧
            firstHomologyMap ι (firstHomologyMap R.bottom (loopClassInt (betaLoop u))) =
              -circleClass γp := by
  intro k
  induction k with
  | zero =>
    intro g f M hM P J hJ n hn
    subst hn
    refine ⟨M, hM, ⟨fun y => ⟨y, fun s => s.1.elim0⟩, by fun_prop⟩, fun p S hS => ?_,
      fun x => rfl, fun b hb j u hu => ?_, fun v => v.elim0⟩
    · refine Eq.trans ?_ (CobordismClass.comp_identity (Quot.mk _ M)).symm
      exact (Quot.sound (Cobordism.IsSurgeryAlong.equivalent_of_isFramedTubes (hJ.isFramedTubes p)
        (isSurgeryRelBoundary_self_of_isEmpty _ _) hS)).symm
    · obtain rfl : u = j := Fin.ext hu
      simp only [← firstHomologyMap_comp_apply]
      have e : ∀ ι : C(M.carrier, {y : M.carrier // ∀ s, y ∉ leafCore P J s}),
          (∀ y, (ι y).1 = y) → ι.comp M.bottom = b := fun ι hι =>
        ContinuousMap.ext fun x => Subtype.ext ((hι _).trans (hb x).symm)
      rw [e _ fun _ => rfl]
      exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro g f M hM P J hJ n hn
    obtain ⟨M', P', J', ι₁, hJ', hL, hpt, huniq, hav, hsurg, htop, hbot⟩ :=
      exists_leafStep M P hJ
    have hn' : f + 3 + 3 * k = n := by omega
    obtain ⟨R, hR, ι₂, hS₂, ht₂, hb₂, hγ₂⟩ := ih M' (hL hM) P' J' hJ' n hn'
    have hq : ∀ (z : {z : M'.carrier // ∀ s, z ∉ leafCore P' J' s}) s,
        ι₁ z.1 ∉ leafCore P J s := by
      rintro z ⟨w, i⟩
      refine Fin.cases ?_ (fun v => ?_) w
      · exact hav i z.1
      · rintro ⟨t, ht⟩
        exact z.2 (v, i) ⟨t, (huniq v _
          (flatYChart_inl_mem_flatYDomain i (leafCoreMap_mem_leafDomain t))
          (flatYChart_leafMaps_mem_flatYTubeRegion i t).1 z.1 ht.symm).symm⟩
    let q : C({z : M'.carrier // ∀ s, z ∉ leafCore P' J' s},
        {y : M.carrier // ∀ s, y ∉ leafCore P J s}) :=
      ⟨fun z => ⟨ι₁ z.1, hq z⟩, by fun_prop⟩
    let b₂ : C(standardSurface (f + 3), {z : M'.carrier // ∀ s, z ∉ leafCore P' J' s}) :=
      ⟨fun x => ⟨M'.bottom x, fun s => param_notMem_leafCore _ s⟩, by fun_prop⟩
    obtain ⟨hold, hnew⟩ := hbot (q.comp b₂) fun x => rfl
    have hpush : ∀ (u : Fin n) (j : Fin (f + 3)), (u : ℕ) = j →
        firstHomologyMap (q.comp ι₂) (firstHomologyMap R.bottom (loopClassInt (alphaLoop u))) =
            firstHomologyMap (q.comp b₂) (loopClassInt (alphaLoop j)) ∧
          firstHomologyMap (q.comp ι₂) (firstHomologyMap R.bottom (loopClassInt (betaLoop u))) =
            firstHomologyMap (q.comp b₂) (loopClassInt (betaLoop j)) := fun u j hu => by
      simp only [firstHomologyMap_comp_apply]
      exact ⟨congrArg _ (hb₂ b₂ (fun _ => rfl) j u hu).1,
        congrArg _ (hb₂ b₂ (fun _ => rfl) j u hu).2⟩
    refine ⟨R, hR, q.comp ι₂, fun p S hS => ?_, fun x => ?_, fun b hb j u hu => ?_, ?_⟩
    · obtain ⟨S', hS'⟩ := M'.exists_isSurgeryAlong P'
        (hJ'.isFramedTubes (Finset.univ.filter fun v => v.succ ∈ p))
      rw [hsurg p S hS S' hS', hS₂ _ S' hS']
      refine (CobordismClass.comp_assoc _ _ _).trans (congrArg (CobordismClass.comp _) ?_)
      have key : ∀ (n : ℕ) (hn : f + 3 * (k + 1) = n) (hn' : f + 3 + 3 * k = n),
          cast (congrArg (LagrangianClass · f) hn) (idTensorPair pairE pairY f (k + 1) p) =
            LagrangianClass.comp
              (cast (congrArg (LagrangianClass · (f + 3)) hn')
                (idTensorPair pairE pairY (f + 3) k (Finset.univ.filter fun v => v.succ ∈ p)))
              ((idClass f).tensor (if 0 ∈ p then pairY else pairE)) := by
        rintro n hn rfl
        rw [idTensorPair_succ_eq_cast_comp, cast_cast, cast_eq, cast_eq]
      rw [key n hn hn']
      rfl
    · exact (congrArg ι₁ (ht₂ x)).trans (htop x)
    · obtain ⟨ha, hb'⟩ := hpush u (Fin.castAdd 3 j) hu
      rw [← ((isSummandMap_sumLeft f 3).map_loopClassInt j).1, hold b hb] at ha
      rw [← ((isSummandMap_sumLeft f 3).map_loopClassInt j).2, hold b hb] at hb'
      exact ⟨ha, hb'⟩
    · intro w
      refine Fin.cases ?_ (fun v => ?_) w <;> intro i γm γp hm hp u hu
      · obtain ⟨ha, hb'⟩ := hpush u (Fin.natAdd f (i + 1)) (by simpa using hu)
        rw [← ((isSummandMap_sumRight f 3).map_loopClassInt (i + 1)).1,
          (hnew i γm γp hm hp).1] at ha
        rw [← ((isSummandMap_sumRight f 3).map_loopClassInt (i + 1)).2,
          (hnew i γm γp hm hp).2] at hb'
        exact ⟨ha, hb'⟩
      · let cm : C(Circle, {z : M'.carrier // ∀ s, z ∉ leafCore P' J' s}) :=
          ⟨fun z => ⟨leafPoint P' J' (v, i) (leafMeridianMap z),
            fun s => (hJ'.leafPoint_notMem_leafCore _ s z).1⟩,
            ((hJ'.continuousOn_leafPoint _).comp_continuous leafMeridianMap.continuous
              leafMeridianMap_mem_leafDomain).subtype_mk _⟩
        let cp : C(Circle, {z : M'.carrier // ∀ s, z ∉ leafCore P' J' s}) :=
          ⟨fun z => ⟨leafPoint P' J' (v, i) (leafParallelMap z),
            fun s => (hJ'.leafPoint_notMem_leafCore _ s z).2⟩,
            ((hJ'.continuousOn_leafPoint _).comp_continuous leafParallelMap.continuous
              leafParallelMap_mem_leafDomain).subtype_mk _⟩
        obtain ⟨ha, hb'⟩ := hγ₂ v i cm cp (fun _ => rfl) (fun _ => rfl) u
          (by simp at hu ⊢; omega)
        have em : q.comp cm = γm := ContinuousMap.ext fun z => Subtype.ext <|
          (hpt v _ (flatYChart_inl_mem_flatYDomain i (leafMeridianMap_mem_leafDomain z))
            (flatYChart_leafMaps_mem_flatYTubeRegion i z).2.2).trans (hm z).symm
        have ep : q.comp cp = γp := ContinuousMap.ext fun z => Subtype.ext <|
          (hpt v _ (flatYChart_inl_mem_flatYDomain i (leafParallelMap_mem_leafDomain z))
            (flatYChart_leafMaps_mem_flatYTubeRegion i z).2.1).trans (hp z).symm
        simp only [firstHomologyMap_comp_apply, ha, hb', map_neg]
        simp only [circleClass, ← firstHomologyMap_comp_apply, em, ep, and_self]

/-- **Surgeries along flat models factor through one cobordism**, in which the meridians and the
longitudes of the new handles are the meridians and, run backwards, the parallels of the
leaves. -/
theorem exists_leafFactor (M : Cobordism g f) (hM : M.IsLagrangian) (P : M.InteriorPiece)
    (J : Fin k → ℝ × ℂ → P.space.carrier) (hJ : IsLeafModel P J) :
    ∃ (R : Cobordism g (f + 3 * k)) (hR : R.IsLagrangian) (ι : C(R.carrier, M.carrier)),
      (∀ s y, ι y ∉ leafCore P J s) ∧
      (∀ (p : Finset (Fin k)) (S : Cobordism g f),
        M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) S →
        Quot.mk _ S = (LagrangianClass.comp (LagrangianClass.mk R hR)
          (idTensorPair pairE pairY f k p)).1) ∧
      ∀ (s₀ : Fin k × Fin 3) (ι' : C(R.carrier, {y : M.carrier // y ∉ leafCore P J s₀})),
        (∀ y, (ι' y).1 = ι y) →
        (∀ (a : ArcIndex g f) (m : C(modelSurface g f, {y : M.carrier // y ∉ leafCore P J s₀})),
          (∀ x, (m x).1 = M.param x) →
          firstHomologyMap ι' (R.meridianClass (leafArc (Sum.inl a))) =
            firstHomologyMap m (modelMeridian a)) ∧
        ∀ (v : Fin k) (i : Fin 3) (γm γp : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀})),
          (∀ z, (γm z).1 = leafPoint P J (v, i) (leafMeridianMap z)) →
          (∀ z, (γp z).1 = leafPoint P J (v, i) (leafParallelMap z)) →
          firstHomologyMap ι' (R.meridianClass (leafArc (Sum.inr (v, i + 1)))) = circleClass γm ∧
            firstHomologyMap ι' (R.longitudeClass (leafArc (Sum.inr (v, i + 1)))) =
              -circleClass γp := by
  obtain ⟨R, hR, ιc, hS, ht, hb, hγ⟩ := exists_leafFactor_all k M hM P J hJ _ rfl
  refine ⟨R, hR, ⟨fun y => (ιc y).1, by fun_prop⟩, fun s y => (ιc y).2 s, hS,
    fun s₀ ι' hι' => ?_⟩
  let incl : C({y : M.carrier // ∀ s, y ∉ leafCore P J s}, {y : M.carrier // y ∉ leafCore P J s₀}) :=
    ⟨fun y => ⟨y.1, y.2 s₀⟩, by fun_prop⟩
  obtain rfl : ι' = incl.comp ιc := ContinuousMap.ext fun y => Subtype.ext (hι' y)
  let b : C(standardSurface f, {y : M.carrier // ∀ s, y ∉ leafCore P J s}) :=
    ⟨fun x => ⟨M.bottom x, fun s => param_notMem_leafCore _ s⟩, by fun_prop⟩
  refine ⟨fun a m hm => ?_, fun v i γm γp hγm hγp => ?_⟩
  · rcases a with x | y
    · rw [leafArc_top]
      refine Eq.trans ?_ (firstHomologyMap_comp_apply m (modelTop g f) _)
      show firstHomologyMap (incl.comp ιc) (firstHomologyMap R.top _) = _
      rw [← firstHomologyMap_comp_apply]
      exact LinearMap.congr_fun (congrArg firstHomologyMap (ContinuousMap.ext fun z =>
        Subtype.ext ((ht z).trans (hm _).symm))) _
    · rw [leafArc_bottom]
      refine Eq.trans ?_ (firstHomologyMap_comp_apply m (modelBottom g f) _)
      show firstHomologyMap (incl.comp ιc) (firstHomologyMap R.bottom _) = _
      rw [firstHomologyMap_comp_apply,
        (hb b (fun _ => rfl) y (Fin.castAdd (3 * k) y) rfl).1, ← firstHomologyMap_comp_apply]
      exact LinearMap.congr_fun (congrArg firstHomologyMap (ContinuousMap.ext fun z =>
        Subtype.ext (hm _).symm)) _
  · obtain ⟨u, hu, huv⟩ := leafArc_slot (g := g) (f := f) v (i + 1)
    rw [hu]
    let cm : C(Circle, {y : M.carrier // ∀ s, y ∉ leafCore P J s}) :=
      ⟨fun z => ⟨leafPoint P J (v, i) (leafMeridianMap z),
        fun s => (hJ.leafPoint_notMem_leafCore _ s z).1⟩,
        ((hJ.continuousOn_leafPoint _).comp_continuous leafMeridianMap.continuous
          leafMeridianMap_mem_leafDomain).subtype_mk _⟩
    let cp : C(Circle, {y : M.carrier // ∀ s, y ∉ leafCore P J s}) :=
      ⟨fun z => ⟨leafPoint P J (v, i) (leafParallelMap z),
        fun s => (hJ.leafPoint_notMem_leafCore _ s z).2⟩,
        ((hJ.continuousOn_leafPoint _).comp_continuous leafParallelMap.continuous
          leafParallelMap_mem_leafDomain).subtype_mk _⟩
    obtain ⟨ha, hb'⟩ := hγ v i cm cp (fun _ => rfl) (fun _ => rfl) u huv
    have em : incl.comp cm = γm := ContinuousMap.ext fun z => Subtype.ext (hγm z).symm
    have ep : incl.comp cp = γp := ContinuousMap.ext fun z => Subtype.ext (hγp z).symm
    show firstHomologyMap (incl.comp ιc) (firstHomologyMap R.bottom _) = _ ∧
      firstHomologyMap (incl.comp ιc) (firstHomologyMap R.bottom _) = _
    simp only [firstHomologyMap_comp_apply, ha, hb', map_neg]
    simp only [circleClass, ← firstHomologyMap_comp_apply, em, ep, and_self]

end FiniteTypeFoundations

end
