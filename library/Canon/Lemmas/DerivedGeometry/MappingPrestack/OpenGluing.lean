import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationGlue
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.InfinityCat.EquivalenceOver

/-!
# Mapping objects out of two full simplicial subsets that satisfy descent

Let two parts `N₁`, `N₂` of `N` be full simplicial subsets closed under edges, with intersection
`N₀`.  If maps into a left fibration `W` descend, on the triples at every point of the base, along
the union of the two parts, then the mapping object of `N` and `W` is equivalent over the base to
the fibre product by paths of those of `N₁` and `N₂` over that of `N₀`.

## Main results

* `InfinityCat.mappingFibration.isEquivalenceOver_openGluing`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- A trivial fibration followed by a map with an inverse up to homotopy over the base is an
equivalence over the base. -/
theorem isEquivalenceOver_of_rlp_of_homotopyInverse [SSet.Quasicategory S] {M M' Q : Over S}
    (hM : SSet.leftFibrations M.hom) (hQ : SSet.leftFibrations Q.hom) {π : M ⟶ M'}
    (hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π.left) (i : M' ⟶ Q) (r : Q ⟶ M')
    (hΦ : ∃ Φ : M'.left ⊗ Δ[1] ⟶ M'.left, SSet.ι₀ ≫ Φ = 𝟙 _ ∧
      SSet.ι₁ ≫ Φ = i.left ≫ r.left ∧ Φ ≫ M'.hom = fst _ _ ≫ M'.hom)
    (hΨ : ∃ Ψ : Q.left ⊗ Δ[1] ⟶ Q.left, SSet.ι₀ ≫ Ψ = 𝟙 _ ∧
      SSet.ι₁ ≫ Ψ = r.left ≫ i.left ∧ Ψ ≫ Q.hom = fst _ _ ≫ Q.hom) :
    IsEquivalenceOver M.hom Q.hom (π ≫ i).left := by
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦh⟩ := hΦ
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨh⟩ := hΨ
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono hπ (⊥ : M'.left.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to M.left) (𝟙 M'.left)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have hσh : σ ≫ M.hom = M'.hom := by rw [← Over.w π, reassoc_of% hσ]
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hπ hσ
  have hHh : H ≫ M.hom = fst _ _ ≫ M.hom := by
    rw [← Over.w π, reassoc_of% hH]
  refine ⟨Over.w _, r.left ≫ σ, by rw [Category.assoc, hσh, Over.w r], ?_, ?_⟩
  · refine CatTransfer.areNaturallyEquivalentOver_trans (SSet.leftFibrations.isCoCartesianFibration hM)
      (G := π.left ≫ σ) ?_ ?_
    · exact SSet.areNaturallyEquivalentOver_of_overHomotopy (T := M) hM H hH₀ hH₁ hHh
    · refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := M) hM (π.left ▷ Δ[1] ≫ Φ ≫ σ) ?_ ?_ ?_
      · rw [SSet.ι₀_comp_assoc, reassoc_of% hΦ₀]
      · rw [SSet.ι₁_comp_assoc, reassoc_of% hΦ₁]
        simp
      · rw [Category.assoc, Category.assoc, hσh, hΦh, whiskerRight_fst_assoc, Over.w π]
  · refine CatTransfer.areNaturallyEquivalentOver_symm (SSet.leftFibrations.isCoCartesianFibration hQ)
      (SSet.areNaturallyEquivalentOver_of_overHomotopy (T := Q) hQ Ψ hΨ₀ ?_ hΨh)
    rw [hΨ₁]
    simp [reassoc_of% hσ]

namespace mappingFibration

variable {N N₀ N₁ N₂ : Over S}

/-- Restriction of the ends along a composite is the composite of the restrictions. -/
theorem precomp_comp' {N' N'' : Over S} (g : N'' ⟶ N') (h : N' ⟶ N) (W : Over S) :
    precomp (g ≫ h) W = precomp h W ≫ precomp g W := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ congrArg (MappingSimplex.mk _) ?_))
  refine (congrArg (· ≫ MappingSimplex.map x) ?_).trans (Category.assoc _ _ _)
  refine Over.OverMorphism.ext ?_
  change _ = (((arrowsOutMap g).app _ ≫ (arrowsOutMap h).app (Over.mk (MappingSimplex.base x)))).left
  rw [Over.comp_left, arrowsOutMap_left, arrowsOutMap_left, arrowsOutMap_left]
  refine triples_ext ?_ ?_ ?_ <;> simp only [Category.assoc, endMap_point, endMap_arrow, endMap_end]
  · rw [reassoc_of% endMap_end]
    simp

/-- A monomorphism is isomorphic to the inclusion of its range. -/
theorem exists_iso_of_range_eq {X T : SSet.{u}} (f : X ⟶ T) [Mono f] {A : T.Subcomplex}
    (hA : SSet.Subcomplex.range f = A) : ∃ e : X ≅ (A : SSet.{u}), e.hom ≫ A.ι = f := by
  subst hA
  exact ⟨asIso (SSet.Subcomplex.toRange f), SSet.Subcomplex.toRange_ι f⟩

/-- **Gluing along two opens.** -/
theorem isEquivalenceOver_openGluing [SSet.Quasicategory S] {W : Over S}
    (hW : SSet.leftFibrations W.hom) {a : N₀ ⟶ N₁} {b : N₀ ⟶ N₂} {c : N₁ ⟶ N} {d : N₂ ⟶ N}
    [Mono c.left] [Mono d.left] (w : a ≫ c = b ≫ d)
    (hab : IsPullback a.left b.left c.left d.left) {P₁ P₂ : Set (N.left _⦋0⦌)}
    (h₁ : ∀ {x y : N.left _⦋0⦌}, SSet.Edge x y → x ∈ P₁ → y ∈ P₁)
    (h₂ : ∀ {x y : N.left _⦋0⦌}, SSet.Edge x y → x ∈ P₂ → y ∈ P₂)
    (hc : SSet.Subcomplex.range c.left = fullSubcomplex N.left P₁)
    (hd : SSet.Subcomplex.range d.left = fullSubcomplex N.left P₂)
    (h : ∀ s : S _⦋0⦌, Restricts
      (subι ((arrowsOut N).obj (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))).hom
        ((fullSubcomplex N.left (P₁ ∪ P₂)).preimage
          (tripleEnd (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).hom N.hom))) W) :
    IsEquivalenceOver (mappingFibration N W).hom
      (pathFibreProduct (precomp a W) (precomp b W)).hom
      (pathFibreProduct.lift (precomp c W) (precomp d W)
        (by rw [← precomp_comp', ← precomp_comp', w])).left := by
  let sq := bicartSq_fullSubcomplex h₁ h₂
  let R := fullSubcomplex N.left (P₁ ∪ P₂)
  let U : Over S := Over.mk (R.ι ≫ N.hom)
  let j : U ⟶ N := Over.homMk R.ι rfl
  -- restriction to the union
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp j W).left := by
    refine rlp_precomp_of_restricts j hW fun s ↦ ?_
    let T : Over S := Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
    have hj : IsPullback (endMap T.hom j.left (Over.w j)) (tripleEnd T.hom U.hom)
        (tripleEnd T.hom N.hom) R.ι := isPullback_endMap T.hom j.left (Over.w j)
    have hR := isPullback_fromPreimage (tripleEnd T.hom N.hom) R
    have hiso : (hR.isoIsPullback _ _ hj).hom ≫ endMap T.hom j.left (Over.w j) =
        (R.preimage (tripleEnd T.hom N.hom)).ι := IsPullback.isoIsPullback_hom_fst _ _ hR hj
    refine Restricts.of_arrowIso ?_ (h s)
    refine Arrow.isoMk (Over.isoMk (hR.isoIsPullback _ _ hj) ?_) (Iso.refl _) ?_
    · change (hR.isoIsPullback _ _ hj).hom ≫ ((arrowsOut U).obj T).hom = _
      rw [← Over.w ((arrowsOutMap j).app T), arrowsOutMap_left, reassoc_of% hiso]
      rfl
    · ext1
      change (hR.isoIsPullback _ _ hj).hom ≫ ((arrowsOutMap j).app T).left = _
      rw [arrowsOutMap_left, hiso]
      exact (Category.comp_id _).symm
  -- the union is the pushout of the parts
  let c' : N₁ ⟶ U := Over.homMk (SSet.Subcomplex.lift c.left
    (hc.le.trans fun _ _ hz v ↦ Or.inl (hz v))) (by
      change _ ≫ R.ι ≫ N.hom = _
      rw [SSet.Subcomplex.lift_ι_assoc, Over.w c])
  let d' : N₂ ⟶ U := Over.homMk (SSet.Subcomplex.lift d.left
    (hd.le.trans fun _ _ hz v ↦ Or.inr (hz v))) (by
      change _ ≫ R.ι ≫ N.hom = _
      rw [SSet.Subcomplex.lift_ι_assoc, Over.w d])
  have hc' : c' ≫ j = c := Over.OverMorphism.ext (by simp [c', j, R])
  have hd' : d' ≫ j = d := Over.OverMorphism.ext (by simp [d', j, R])
  obtain ⟨e₁, he₁⟩ := exists_iso_of_range_eq c.left hc
  obtain ⟨e₂, he₂⟩ := exists_iso_of_range_eq d.left hd
  have hint : IsPullback (SSet.Subcomplex.homOfLE sq.le₁₂) (SSet.Subcomplex.homOfLE sq.le₁₃)
      (fullSubcomplex N.left P₁).ι (fullSubcomplex N.left P₂).ι := by
    refine IsPullback.mk' rfl (fun _ _ _ e _ ↦ (cancel_mono (SSet.Subcomplex.homOfLE sq.le₁₂)).1 e)
      fun Z p q hpq ↦ ?_
    have hle : SSet.Subcomplex.range (p ≫ (fullSubcomplex N.left P₁).ι) ≤
        fullSubcomplex N.left (P₁ ∩ P₂) := by
      rintro m _ ⟨z, rfl⟩ v
      refine ⟨(p.app m z).2 v, ?_⟩
      have := (q.app m z).2 v
      rwa [← congrArg (fun f : Z ⟶ N.left ↦ f.app m z) hpq.symm] at *
    refine ⟨SSet.Subcomplex.lift _ hle, ?_, ?_⟩
    · rw [← cancel_mono (fullSubcomplex N.left P₁).ι]
      rfl
    · rw [← cancel_mono (fullSubcomplex N.left P₂).ι, hpq.symm]
      rfl
  have hab' : IsPullback (a.left ≫ e₁.hom) (b.left ≫ e₂.hom) (fullSubcomplex N.left P₁).ι
      (fullSubcomplex N.left P₂).ι :=
    hab.of_iso (Iso.refl _) e₁ e₂ (Iso.refl _) (by simp) (by simp) (by simp [he₁]) (by simp [he₂])
  let e₀ := hab'.isoIsPullback _ _ hint
  have H : IsPushout a.left b.left c'.left d'.left := by
    refine (SSet.Subcomplex.BicartSq.isPushout sq).of_iso e₀.symm e₁.symm e₂.symm (Iso.refl _)
      ?_ ?_ ?_ ?_
    · rw [← cancel_mono e₁.hom]
      simp [e₀]
    · rw [← cancel_mono e₂.hom]
      simp [e₀]
    · rw [← cancel_epi e₁.hom, ← cancel_mono R.ι]
      simp [he₁, c', R]
    · rw [← cancel_epi e₂.hom, ← cancel_mono R.ι]
      simp [he₂, d', R]
  have : Mono a.left := hab.mono_fst_of_mono
  have hP := isPullback_precomp W H
  have hP' : IsPullback (precomp c' W).left (precomp d' W).left (precomp a W).left
      (precomp b W).left := hP.map (Over.forget S)
  let φ : mappingFibration U W ⟶ pathFibreProduct.strict (precomp a W) (precomp b W) :=
    Over.homMk hP'.isoPullback.hom (by
      change _ ≫ pullback.fst _ _ ≫ _ = _
      rw [IsPullback.isoPullback_hom_fst_assoc]
      exact Over.w (precomp c' W))
  let φ' : pathFibreProduct.strict (precomp a W) (precomp b W) ⟶ mappingFibration U W :=
    Over.homMk hP'.isoPullback.inv (by rw [Iso.inv_comp_eq]; exact (Over.w φ).symm)
  obtain ⟨r, -, ⟨Φ, hΦ₀, hΦ₁, hΦh⟩, Ψ, hΨ₀, hΨ₁, hΨh⟩ :=
    pathFibreProduct.exists_strictification (precomp a W) (precomp b W)
      (leftFibrations_precomp a hW)
  have e : pathFibreProduct.lift (precomp c W) (precomp d W)
        (by rw [← precomp_comp', ← precomp_comp', w]) =
      precomp j W ≫ φ ≫ pathFibreProduct.ofStrict (precomp a W) (precomp b W) := by
    have hl := pathFibreProduct.lift_projections (precomp c W) (precomp d W)
      (show precomp c W ≫ precomp a W = precomp d W ≫ precomp b W by
        rw [← precomp_comp', ← precomp_comp', w])
    have hs := pathFibreProduct.lift_projections
      (T := pathFibreProduct.strict (precomp a W) (precomp b W))
      (Over.homMk (pullback.fst (precomp a W).left (precomp b W).left) rfl)
      (Over.homMk (pullback.snd (precomp a W).left (precomp b W).left) (by
        change _ ≫ _ = pullback.fst _ _ ≫ _
        rw [← Over.w (precomp a W), ← Over.w (precomp b W), pullback.condition_assoc]))
      (Over.OverMorphism.ext pullback.condition)
    refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
    · rw [hl.1, ← hc', precomp_comp']
      simp only [Over.comp_left, Category.assoc]
      rw [show (pathFibreProduct.ofStrict _ _).left ≫ _ = _ from hs.1]
      simp [φ]
    · rw [hl.2.1, ← hd', precomp_comp']
      simp only [Over.comp_left, Category.assoc]
      rw [show (pathFibreProduct.ofStrict _ _).left ≫ _ = _ from hs.2.1]
      simp [φ]
    · rw [hl.2.2]
      simp only [Over.comp_left, comp_whiskerRight, Category.assoc]
      rw [show ((pathFibreProduct.ofStrict _ _).left ▷ _) ≫ _ = _ from hs.2.2]
      simp [φ, ← hc', precomp_comp']
  rw [e]
  refine isEquivalenceOver_of_rlp_of_homotopyInverse (leftFibrations_hom hW)
    (pathFibreProduct.leftFibrations_hom _ _ (leftFibrations_hom hW) (leftFibrations_hom hW)
      (leftFibrations_hom hW)) hrlp (φ ≫ pathFibreProduct.ofStrict _ _) (r ≫ φ')
    ⟨φ.left ▷ Δ[1] ≫ Φ ≫ φ'.left, ?_, ?_, ?_⟩ ⟨Ψ, hΨ₀, ?_, hΨh⟩
  · rw [SSet.ι₀_comp_assoc, reassoc_of% hΦ₀]
    exact hP'.isoPullback.hom_inv_id
  · rw [SSet.ι₁_comp_assoc, reassoc_of% hΦ₁]
    simp
  · rw [Category.assoc, Category.assoc, Over.w φ', hΦh, whiskerRight_fst_assoc, Over.w φ]
  · rw [hΨ₁]
    simp [φ, φ']

end mappingFibration

end InfinityCat
