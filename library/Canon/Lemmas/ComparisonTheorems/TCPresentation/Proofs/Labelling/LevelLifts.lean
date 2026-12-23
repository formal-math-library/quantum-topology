/-
Lifts of families of values to the spaces of algebras.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionQuasicategory
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelFamilies

/-!
# Lifts of families of values

The values of a family of algebras, indexed by a simplicial set `L`, lie over the base, and its
edges have invertible values.  Conversely, evaluation at the identity of `⟨1⟩` is a trivial
fibration.  So every family of values over the base with invertible edges is that of a family of
algebras, which can be prescribed on a part of `L` with all vertices and is constant on every face
on which the given data are constant.

## Main results

* `ComparisonTheorems.TCPresentation.levelValue_comp_proj`,
  `ComparisonTheorems.TCPresentation.isEquivalenceEdge_levelValue`
* `ComparisonTheorems.TCPresentation.exists_lift_levelValue`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section General

/-- A trivial fibration lifts maps out of a product, with the lift prescribed over a simplicial
subset of each factor. -/
theorem exists_lift_unionProd {C L D E : SSet.{u}} {a : D ⟶ E}
    (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a) {B : C.Subcomplex} {A : L.Subcomplex}
    {b : (B : SSet.{u}) ⊗ L ⟶ D} {g : C ⊗ (A : SSet.{u}) ⟶ D} {h : C ⊗ L ⟶ E}
    (hbg : B.ι ▷ (A : SSet.{u}) ≫ g = (B : SSet.{u}) ◁ A.ι ≫ b) (hb : b ≫ a = B.ι ▷ L ≫ h)
    (hg : g ≫ a = C ◁ A.ι ≫ h) :
    ∃ H : C ⊗ L ⟶ D, H ≫ a = h ∧ B.ι ▷ L ≫ H = b ∧ C ◁ A.ι ≫ H = g := by
  have sq := Subcomplex.unionProd.isPushout B A
  have := ha (B.unionProd A).ι (inferInstanceAs (Mono (Subcomplex.ι _)))
  have w : CommSq (sq.desc g b hbg) (B.unionProd A).ι a h := ⟨by
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc, hg, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [sq.inr_desc_assoc, hb, Subcomplex.unionProd.ι₂_ι_assoc]⟩
  refine ⟨w.lift, w.fac_right, ?_, ?_⟩
  · rw [← Subcomplex.unionProd.ι₂_ι B A, Category.assoc, w.fac_left, sq.inr_desc]
  · rw [← Subcomplex.unionProd.ι₁_ι B A, Category.assoc, w.fac_left, sq.inl_desc]

/-- A map has its values in the locus where two maps agree if they agree after it. -/
theorem range_le_eqLocus_iff {C D E : SSet.{u}} {f f' : D ⟶ E} {r : C ⟶ D} :
    Subcomplex.range r ≤ eqLocus f f' ↔ r ≫ f = r ≫ f' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext Δ x
    exact h Δ ⟨x, rfl⟩
  · rintro Δ _ ⟨x, rfl⟩
    exact congrArg (fun φ : C ⟶ E => φ.app Δ x) h

/-- Two maps out of a product agree over a largest simplicial subset of the first factor. -/
theorem exists_largest_agree {C L E : SSet.{u}} (f f' : C ⊗ L ⟶ E) :
    ∃ B : C.Subcomplex, ∀ {C' : SSet.{u}} (r : C' ⟶ C),
      Subcomplex.range r ≤ B ↔ r ▷ L ≫ f = r ▷ L ≫ f' := by
  refine ⟨eqLocus (MonoidalClosed.curry ((β_ L C).hom ≫ f))
    (MonoidalClosed.curry ((β_ L C).hom ≫ f')), fun r => ?_⟩
  rw [range_le_eqLocus_iff, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_injective.eq_iff,
    BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, cancel_epi]

end General

section Power

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The evaluation of a power is a trivial fibration to the pullback. -/
theorem exists_rlp_powerEval (hq : IsCoCartesianFibration q) (n : ℕ) (k : SegalGamma) :
    ∃ (E : SSet.{u}) (t : E ⟶ V) (p : E ⟶ NDelta.{u} n)
      (_ : IsPullback t p q (CartesianMonoidalCategory.lift (SSet.const (gammaIdentity k)) (𝟙 _) ≫
        InfinityCat.gammaBase.{u} n k)) (a : (deltaPower q n k : SSet.{u}) ⟶ E),
      a ≫ p = deltaPower.proj q n k ∧ a ≫ t = powerEval q n k ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp a := by
  let g : NDelta.{u} n ⟶ NFin.{u} := CartesianMonoidalCategory.lift
    (SSet.const (gammaIdentity k)) (𝟙 _) ≫ InfinityCat.gammaBase.{u} n k
  obtain ⟨a, ha₁, ha₂, ha⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj k)) (g := InfinityCat.gammaBase.{u} n k) Under.mkIdInitial
    (IsPullback.of_hasPullback q g)
  refine ⟨_, _, _, IsPullback.of_hasPullback q g, a, ha₁, ha₂.trans ?_, ha⟩
  refine ((comp_lift_const_uncurry (gammaIdentity k) _ (𝟙 _) ((deltaPower q n k).ι ≫ fst _ _) (𝟙 _)
    ?_).trans (Category.comp_id _)).symm.trans (Category.assoc _ _ _)
  rw [Category.comp_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- A map of values over the base lifts to a power, with the lift prescribed over a simplicial
subset of each factor. -/
theorem exists_lift_power (hq : IsCoCartesianFibration q) {n : ℕ} {k : SegalGamma} {C L : SSet.{u}}
    {t : C ⟶ NDelta.{u} n} {B : C.Subcomplex} {A : L.Subcomplex}
    {b : (B : SSet.{u}) ⊗ L ⟶ deltaPower q n k} {g : C ⊗ (A : SSet.{u}) ⟶ deltaPower q n k}
    {h : C ⊗ L ⟶ V} (hbg : B.ι ▷ (A : SSet.{u}) ≫ g = (B : SSet.{u}) ◁ A.ι ≫ b)
    (hb : b ≫ powerEval q n k = B.ι ▷ L ≫ h) (hg : g ≫ powerEval q n k = C ◁ A.ι ≫ h)
    (hbt : b ≫ deltaPower.proj q n k = fst _ _ ≫ B.ι ≫ t)
    (hgt : g ≫ deltaPower.proj q n k = fst _ _ ≫ t)
    (ht : h ≫ q = fst _ _ ≫ t ≫ CartesianMonoidalCategory.lift (SSet.const (gammaIdentity k))
      (𝟙 _) ≫ InfinityCat.gammaBase.{u} n k) :
    ∃ H : C ⊗ L ⟶ deltaPower q n k, H ≫ powerEval q n k = h ∧
      H ≫ deltaPower.proj q n k = fst _ _ ≫ t ∧ B.ι ▷ L ≫ H = b ∧ C ◁ A.ι ≫ H = g := by
  obtain ⟨E, s, p, sq, a, hap, hat, ha⟩ := exists_rlp_powerEval hq n k
  have hc : h ≫ q = (fst _ _ ≫ t) ≫ CartesianMonoidalCategory.lift (SSet.const (gammaIdentity k))
      (𝟙 _) ≫ InfinityCat.gammaBase.{u} n k := by
    rw [ht, Category.assoc]
  obtain ⟨H, hH, hHb, hHg⟩ := exists_lift_unionProd ha (h := sq.lift _ _ hc) hbg
    (by
      apply sq.hom_ext
      · rw [Category.assoc, Category.assoc, hat, sq.lift_fst, hb]
      · rw [Category.assoc, Category.assoc, hap, sq.lift_snd, hbt, whiskerRight_fst_assoc])
    (by
      apply sq.hom_ext
      · rw [Category.assoc, Category.assoc, hat, sq.lift_fst, hg]
      · rw [Category.assoc, Category.assoc, hap, sq.lift_snd, hgt, whiskerLeft_fst_assoc])
  exact ⟨H, by rw [← hat, reassoc_of% hH, sq.lift_fst], by rw [← hap, reassoc_of% hH, sq.lift_snd],
    hHb, hHg⟩

end Power

section Rows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {K K' : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- The map between the ambient simplicial sets of the powers at two multi-indices. -/
noncomputable abbrev rowBaseMap (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (w : K' ⟶ K) :
    rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K) ⟶
      rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K') :=
  (ihom _).map (𝒱.map ((dropFunctor (n + 1) m).map w).op) ▷ NDelta.{u} n

/-- The maps of three variables are natural in the multi-index. -/
theorem totalMap_rowsAmbient_map (w : K' ⟶ K)
    (x : L ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) :
    totalMap (P := rowBase 𝒱 n (1 : ℕ) _) (x ≫ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).map w.op) =
      chainDomainMap w ▷ L ≫ totalMap (P := rowBase 𝒱 n (1 : ℕ) _) x ≫ rowBaseMap 𝒱 w := by
  refine Eq.trans ?_ ((totalMap_pre (x ≫ (ihom _).map ((ihom _).map (rowBaseMap 𝒱 w))) _ _).trans
    (congrArg (_ ≫ ·) (totalMap_map (P := rowBase 𝒱 n (1 : ℕ) _) x (rowBaseMap 𝒱 w))))
  exact congrArg totalMap (Category.assoc _ _ _).symm

variable {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (hι : IsAlgRowsEmbedding π ι)

include hπ hι

/-- The values of a family of algebras lie over the base. -/
theorem levelValue_comp_proj (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    levelValue (G ≫ (ι.app (1 : ℕ)).app (op K)) ≫ π.app _ =
      fst _ _ ≫ fst _ _ ≫ valueBase (1 : ℕ) _ := by
  obtain ⟨F, hF, hFp, -⟩ := exists_power_family hι G
  obtain ⟨E, t, p, sq, a, hap, hat, -⟩ :=
    exists_rlp_powerEval (hπ (op ((dropFunctor (n + 1) m).obj K))).1 n (1 : ℕ)
  have h : levelValue (G ≫ (ι.app (1 : ℕ)).app (op K)) = totalMap F ≫ powerEval _ n (1 : ℕ) :=
    (congrArg levelValue hF).symm.trans ((congrArg (· ≫ rowEval 𝒱 (1 : ℕ) _)
      (totalMap_map F (levelPower π n K).ι)).trans (Category.assoc _ _ _))
  rw [h, Category.assoc, ← hat, Category.assoc, sq.w, reassoc_of% hap, reassoc_of% hFp]

/-- The values of the edges of a family of algebras are equivalences. -/
theorem isEquivalenceEdge_levelValue (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K))
    (x : (chainDomain.{u} n m K) _⦋0⦌) (e : L _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' ((levelValue (G ≫ (ι.app (1 : ℕ)).app (op K))).app _
      ((chainDomain n m K).σ 0 x, e))) := by
  have := kanComplex_of_isAlgRows hπ ⟨ι, hι⟩ (1 : ℕ) (op K)
  have h := isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_of_kanComplex (G.app _ e))
    (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ levelValue ((ι.app (1 : ℕ)).app (op K)))
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ h
  rw [levelValue_comp]
  exact congrArg ((levelValue ((ι.app (1 : ℕ)).app (op K))).app (op ⦋1⦌))
    (Prod.ext (const_app_one x (G.app _ e)) rfl)

/-- **Lifts of families of values.** A family of values over the base, with invertible edges, is
that of a family in the space of algebras which is given on a part with all vertices.  On every
face on which the given data are constant the family is constant. -/
theorem exists_lift_levelValue {A : L.Subcomplex} (hA : ∀ x : L _⦋0⦌, x ∈ A.obj (op ⦋0⦌))
    (x₀ : L _⦋0⦌) {g : (A : SSet.{u}) ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    {h : chainDomain n m K ⊗ L ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (hg : levelValue (g ≫ (ι.app (1 : ℕ)).app (op K)) = _ ◁ A.ι ≫ h)
    (hb : h ≫ π.app _ = fst _ _ ≫ fst _ _ ≫ valueBase (1 : ℕ) _)
    (he : ∀ (x : (chainDomain n m K) _⦋0⦌) (e : L _⦋1⦌),
      IsEquivalenceEdge_o (Edge.mk' (h.app _ ((chainDomain n m K).σ 0 x, e)))) :
    ∃ G : L ⟶ (Y.obj (1 : ℕ)).obj (op K), A.ι ≫ G = g ∧
      levelValue (G ≫ (ι.app (1 : ℕ)).app (op K)) = h ∧
        ∀ {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K)
          [IsIso ((dropFunctor (n + 1) m).map w)] (y : ((Y.obj (1 : ℕ)).obj (op K')) _⦋0⦌)
          (v : chainDomain n m K' ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))),
          g ≫ (Y.obj (1 : ℕ)).map w.op = SSet.const y → chainDomainMap w ▷ L ≫ h = fst _ _ ≫ v →
            G ≫ (Y.obj (1 : ℕ)).map w.op = SSet.const y := by
  let C := chainDomain.{u} n m K
  let D := levelPower π n K
  obtain ⟨U, hU, hUp, hUv⟩ := exists_power_family hι (K := K) (𝟙 _)
  let T : C ⊗ (Y.obj (1 : ℕ)).obj (op K) ⟶ (D : SSet.{u}) := totalMap U
  have hT : ∀ {M : SSet.{u}} (x : M ⟶ (Y.obj (1 : ℕ)).obj (op K)),
      totalMap (P := rowBase 𝒱 n (1 : ℕ) _) (x ≫ (ι.app (1 : ℕ)).app (op K)) =
        C ◁ x ≫ T ≫ D.ι := fun x =>
    (congrArg (fun φ => totalMap (x ≫ φ)) (hU.trans (Category.id_comp _)).symm).trans
      ((totalMap_comp x _).trans (congrArg (C ◁ x ≫ ·) (totalMap_map U D.ι)))
  let a₀ : (A : SSet.{u}) _⦋0⦌ := ⟨x₀, hA x₀⟩
  let y₀ := g.app _ a₀
  let z₀ : C ⟶ (D : SSet.{u}) := CartesianMonoidalCategory.lift (𝟙 C) (SSet.const y₀) ≫ T
  obtain ⟨B₁, hB₁⟩ := exists_largest_agree h (fst C L ≫ z₀ ≫ powerEval _ n (1 : ℕ))
  obtain ⟨B₂, hB₂⟩ := exists_largest_agree (C ◁ g ≫ T) (fst C (A : SSet.{u}) ≫ z₀)
  let B := B₁ ⊓ B₂
  let t : C ⟶ NDelta.{u} n := fst _ _ ≫ NDelta.overProj.{u} _
  have hz : z₀ ≫ deltaPower.proj _ n (1 : ℕ) = t := by
    rw [Category.assoc, hUp, lift_fst_assoc, Category.id_comp]
  have hr : Subcomplex.range B.ι ≤ B := (Subfunctor.range_ι B).le
  obtain ⟨H, hH, hHp, hHb, hHg⟩ := exists_lift_power (hπ _).1 (t := t) (B := B)
    (b := fst _ _ ≫ B.ι ≫ z₀) (g := C ◁ g ≫ T) (h := h)
    (((hB₂ B.ι).1 (hr.trans inf_le_right)).trans
      (by rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc]))
    (by rw [(hB₁ B.ι).1 (hr.trans inf_le_left), whiskerRight_fst_assoc, Category.assoc,
      Category.assoc])
    (Eq.trans (by simp only [Category.assoc]; rfl)
      ((congrArg (· ≫ rowEval 𝒱 (1 : ℕ) _) (hT g)).symm.trans hg))
    (by rw [Category.assoc, Category.assoc, hz])
    (by rw [Category.assoc, hUp, whiskerLeft_fst_assoc])
    (hb.trans (by simp only [t, Category.assoc]; rfl))
  obtain ⟨F, rfl⟩ := exists_totalMap_eq H
  have hF : A.ι ≫ F = g ≫ U := totalMap_injective
    ((totalMap_comp A.ι F).trans (hHg.trans (totalMap_comp g U).symm))
  obtain ⟨G, hG⟩ := exists_level_family hπ hι (F := F) hHp (fun j x => by
      have e := congrArg (fun φ : (A : SSet.{u}) ⟶ levelChains π n K =>
        (MonoidalClosed.uncurry φ).app (op ⦋0⦌) (j, ⟨x, hA x⟩)) hF
      dsimp only at e
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left] at e
      exact (congrArg (· ∈ (rowAlg π n (1 : ℕ) _ _).obj (op ⦋0⦌)) e).mpr (hUv j _)) fun x e => by
    rw [hH]
    exact he x e
  have := (hι (1 : ℕ) K).1
  have hGT : totalMap (P := rowBase 𝒱 n (1 : ℕ) _) (G ≫ (ι.app (1 : ℕ)).app (op K)) =
      totalMap F ≫ D.ι := (congrArg totalMap hG).trans (totalMap_map F D.ι)
  refine ⟨G, ?_, ?_, fun {K'} w _ y v hy hv => ?_⟩
  · rw [← cancel_mono ((ι.app (1 : ℕ)).app (op K)), Category.assoc, hG]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ levelChainsIncl π K) hF).trans
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (hU.trans (Category.id_comp _)))))
  · exact (congrArg (· ≫ rowEval 𝒱 (1 : ℕ) _) hGT).trans ((Category.assoc _ _ _).trans hH)
  · let r := chainDomainMap.{u} w
    let φ := rowBaseMap 𝒱 w
    have : Mono φ := inferInstance
    have := (hι (1 : ℕ) K').1
    have hφ : ∀ {M : SSet.{u}} (x : M ⟶ (Y.obj (1 : ℕ)).obj (op K)),
        r ▷ M ≫ totalMap (P := rowBase 𝒱 n (1 : ℕ) _) (x ≫ (ι.app (1 : ℕ)).app (op K)) ≫ φ =
          totalMap (P := rowBase 𝒱 n (1 : ℕ) _)
            ((x ≫ (Y.obj (1 : ℕ)).map w.op) ≫ (ι.app (1 : ℕ)).app (op K')) := fun x =>
      (totalMap_rowsAmbient_map w _).symm.trans (congrArg totalMap ((Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) ((ι.app (1 : ℕ)).naturality w.op).symm).trans
          (Category.assoc _ _ _).symm)))
    have hw : ∀ M : SSet.{u}, (SSet.const y₀ : M ⟶ _) ≫ (Y.obj (1 : ℕ)).map w.op = SSet.const y :=
      fun M => by
        have e := congrArg ((SSet.const a₀ : M ⟶ (A : SSet.{u})) ≫ ·) hy
        rw [comp_const, ← Category.assoc, const_comp] at e
        exact e
    have hc : ∀ M : SSet.{u}, C ◁ (SSet.const y₀ : M ⟶ _) ≫ T = fst C M ≫ z₀ := fun M => by
      rw [← Category.assoc]
      refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp
      · simp
    have key : ∀ {M : SSet.{u}} (x : M ⟶ (Y.obj (1 : ℕ)).obj (op K)),
        ((r ▷ M ≫ C ◁ x ≫ T) ≫ D.ι) ≫ φ = totalMap (P := rowBase 𝒱 n (1 : ℕ) _)
          ((x ≫ (Y.obj (1 : ℕ)).map w.op) ≫ (ι.app (1 : ℕ)).app (op K')) := fun x =>
      Eq.trans (by simp only [Category.assoc])
        ((congrArg (fun z => r ▷ _ ≫ z ≫ φ) (hT x)).symm.trans (hφ x))
    have hx : CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x₀) ≫ h =
        z₀ ≫ powerEval _ n (1 : ℕ) := by
      have e : CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x₀) =
          CartesianMonoidalCategory.lift (𝟙 C) (SSet.const a₀) ≫ C ◁ A.ι := by
        rw [CartesianMonoidalCategory.lift_whiskerLeft, const_comp]
        rfl
      rw [e, ← hH, Category.assoc, reassoc_of% hHg, lift_whiskerLeft_assoc, const_comp,
        Category.assoc]
    have hrB : Subcomplex.range r ≤ B := by
      refine le_inf ((hB₁ r).2 ?_) ((hB₂ r).2 ?_)
      · rw [hv, whiskerRight_fst_assoc, ← hx]
        refine congrArg (fst _ _ ≫ ·) ?_
        have e : r ≫ CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x₀) =
            CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x₀) ≫ r ▷ L := by
          rw [CartesianMonoidalCategory.lift_whiskerRight, comp_lift, comp_const,
            Category.comp_id, Category.id_comp]
        rw [reassoc_of% e, hv, lift_fst_assoc, Category.id_comp]
      · rw [← hc, ← cancel_mono D.ι, ← cancel_mono φ, key, key, hy, hw]
    have hrF : r ▷ L ≫ totalMap F = r ▷ L ≫ C ◁ (SSet.const y₀ : L ⟶ _) ≫ T := by
      rw [hc, whiskerRight_fst_assoc, ← Subcomplex.lift_ι r hrB, comp_whiskerRight_assoc, hHb,
        whiskerRight_fst_assoc, Category.assoc]
    refine (cancel_mono ((ι.app (1 : ℕ)).app (op K'))).1 (totalMap_injective ?_)
    rw [← hw L]
    refine Eq.trans ?_ (key _)
    rw [← hrF]
    exact (hφ G).symm.trans ((congrArg (fun z => r ▷ L ≫ z ≫ φ) hGT).trans (by
      simp only [Category.assoc]))

end Rows

end ComparisonTheorems.TCPresentation
