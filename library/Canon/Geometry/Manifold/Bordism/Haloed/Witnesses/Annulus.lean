import Canon.Geometry.Manifold.Bordism.Halation.Composite.Sanity
import Canon.Geometry.Manifold.Bordism.Halation.Sanity
import Canon.Geometry.Manifold.Bordism.Haloed.Sanity
import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.IntervalSqueeze
import Canon.Lemmas.Manifold.SmoothLeftInverse

/-!
# The annulus as a haloed 2-bordism

* `AdditionalLemmas.HaloedAnnulus.circle`: the circle, as a haloed 1-bordism from the empty manifold to
  itself.
* `AdditionalLemmas.HaloedAnnulus.annulus`: the annulus `S¹ × [0, 1]`, as a haloed 2-bordism from the
  circle to itself.
* `AdditionalLemmas.HaloedAnnulus.squeezeUpGerm`: the annulus squeezed to half its height.
-/

open Set Topology Manifold Module TopologicalSpace SmoothManifoldCat HaloedBordism
open HaloedBordism.EmptyBordism CodimOneHaloedSanity
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.HaloedAnnulus

/-- The circle in itself. -/
def circleLowEmb : InteriorEmbedding circleCat circleCat :=
  ⟨id, IsSmoothEmbedding.id, by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The circle has codimension `0` in itself. -/
theorem circleLowEmb_codim : circleLowEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, tsub_self]

/-- The annulus has codimension `0` in `S¹ × ℝ`. -/
theorem cylinderEmb_codim : cylinderEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    finrank_euclideanSpace, Fintype.card_unique, tsub_self]

/-- The zero section of `S¹ × ℝ` over an open subset of the circle is a smooth embedding. -/
theorem isSmoothEmbedding_zeroSection : Manifold.IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
    (fun p : (⊤ : Opens Circle) => ((p : Circle), (0 : ℝ))) := by
  have hf : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : (⊤ : Opens Circle) => ((p : Circle), (0 : ℝ))) :=
    contMDiff_subtype_val.prodMk contMDiff_const
  have hg : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      (fun p : Circle × ℝ => (⟨p.1, trivial⟩ : (⊤ : Opens Circle))) univ :=
    ((ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_fst).contMDiffOn
  have hN : IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (Circle × ℝ) := inferInstance
  simp only [← modelWithCornersSelf_prod] at hf hg hN ⊢
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1) × ℝ) (Circle × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) (Circle × ℝ))
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) ∞ (Circle × ℝ) := hN
  exact Manifold.isSmoothEmbedding_of_contMDiffOn_leftInverse (E' := EuclideanSpace ℝ (Fin 1) × ℝ)
    (by simp) isOpen_univ (fun _ => trivial) hf hg fun _ => rfl

/-- The halo `S¹ ⊆ S¹ ⊆ S¹ × ℝ` of the circle, cooriented by the direction of `ℝ`. -/
def circleHalo : circleCat.HaloPair 0 where
  low := ⟨circleCat, circleLowEmb, by
    simp only [InteriorEmbedding.dim, finrank_euclideanSpace, Fintype.card_unique, zero_add],
    HalationChecks.coorientationOfCodimZero _ circleLowEmb_codim⟩
  top := circle_prepWitness.halo
  incl := ⟨⟨⊤, subset_univ _, by
      simp only [Opens.coe_top, ModelWithCorners.interior_eq_univ, subset_univ]⟩,
    ⟨fun p => ((p : Circle), (0 : ℝ)), isSmoothEmbedding_zeroSection,
      fun _ _ => (Set.ext_iff.1 (ModelWithCorners.interior_eq_univ (I := (𝓡 1).prod 𝓘(ℝ, ℝ))
        (M := Circle × ℝ)) _).2 trivial⟩, fun _ => rfl⟩

/-- The circle, as a haloed 1-bordism from the empty manifold to itself. -/
def circle : HaloedBordism emptyObj emptyObj where
  W := circleCat
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstance
  halo := circleHalo
  inclIn := isEmptyElim
  inclOut := isEmptyElim
  injective := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  disjoint_range := Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x
  range_union := by
    rw [range_eq_empty, union_empty, ModelWithCorners.Boundaryless.boundary_eq_empty]
  idIn := emptyHaloHom _ _
  idIn_normal x := isEmptyElim x
  idIn_top_normal x := isEmptyElim x
  idOut := emptyHaloHom _ _
  idOut_normal x := isEmptyElim x
  idOut_top_normal x := isEmptyElim x

/-- The halation `S¹ × [0, 1] ⊆ S¹ × ℝ` of the annulus. -/
def annulusHalo : annulusCat.CoorientedHalation 2 :=
  ⟨cylCat, cylinderEmb, by
    simp only [InteriorEmbedding.dim, finrank_prod, finrank_self, finrank_euclideanSpace,
      Fintype.card_unique, Nat.reduceAdd],
    HalationChecks.coorientationOfCodimZero _ cylinderEmb_codim⟩

/-- The circle `S¹ × {c}` is a smooth closed submanifold of the annulus. -/
theorem isSmoothClosedEmbedding_circle (c : Icc (0 : ℝ) 1) :
    Bordism.IsSmoothClosedEmbedding circleCat.I annulusCat.I fun z : Circle => (z, c) := by
  have hc : Continuous fun z : Circle => (z, c) := by fun_prop
  refine ⟨contMDiff_id.prodMk contMDiff_const, hc.isClosedEmbedding fun _ _ h =>
    congrArg Prod.fst h, fun z => ?_⟩
  have h : HasMFDerivAt circleCat.I annulusCat.I (fun z : Circle => (id z, c)) z
      ((ContinuousLinearMap.id ℝ _).prod 0) :=
    (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const c z)
  rw [show (fun z : Circle => (z, c)) = fun z => (id z, c) from rfl, h.mfderiv]
  exact fun u v huv => congrArg Prod.fst huv

/-- The annulus `S¹ × [0, 1]`, as a haloed 2-bordism from the circle to itself. -/
def annulus : circle.TwoBordism circle (.refl emptyObj) (.refl emptyObj) where
  S := annulusCat
  finrank_eq := by
    simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_unique, Nat.reduceAdd]
  compactSpace := inferInstance
  halo := annulusHalo
  gV z := (z, IdSquare.i₀)
  gW z := (z, IdSquare.i₁)
  fA p := isEmptyElim p.1
  fB p := isEmptyElim p.1
  isEmbedding := ⟨isSmoothClosedEmbedding_circle _, isSmoothClosedEmbedding_circle _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, emptyObj.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, emptyObj.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _⟩
  disjoint := ⟨Set.disjoint_left.2 fun _ ⟨_, h⟩ ⟨_, h'⟩ =>
      zero_ne_one (congrArg Subtype.val (congrArg Prod.snd (h.trans h'.symm))),
    Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.1⟩
  union_eq := by
    have h (f : emptyObj.X.M × unitInterval → annulusCat.M) : range f = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.1
    exact (congrArg₂ (· ∪ ·) rfl ((congrArg₂ (· ∪ ·) (h _) (h _)).trans (union_empty ∅))).trans
      ((union_empty _).trans cylinder_prepWitness.range_union)
  inter_eq := by
    have hb : circleCat.I.boundary circleCat.M = ∅ :=
      ModelWithCorners.Boundaryless.boundary_eq_empty
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨-, ⟨p, -⟩ | ⟨p, -⟩⟩ <;> exact isEmptyElim p.1
    · rintro (⟨z, hz, -⟩ | ⟨z, hz, -⟩) <;> exact ((Set.ext_iff.1 hb z).1 hz).elim
  corner := ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩
  germV := cylEndGerm 0
  germV_normal := cylEndGerm_isNormalTo 0 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germW := cylEndGerm 1
  germW_normal := cylEndGerm_isNormalTo 1 (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  germA := emptyVerticalGerm _ _ _ _
  germB := emptyVerticalGerm _ _ _ _
  germ_corner_A := ⟨emptyGerm _ _ _, ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩,
    ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩⟩
  germ_corner_B := ⟨emptyGerm _ _ _, ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩,
    ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩⟩

/-- The diffeomorphisms of `S¹ × ℝ`. -/
abbrev CylinderDiffeo : Type := Diffeomorph cylCat.I cylCat.I cylCat.M cylCat.M ∞

/-- The translation `(z, t) ↦ (z, t + c)`. -/
def raise (c : ℝ) : CylinderDiffeo :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    { toEquiv := Equiv.addRight c
      contMDiff_toFun := contMDiff_id.add contMDiff_const
      contMDiff_invFun := contMDiff_id.sub contMDiff_const }

/-- The germ of the halation of the circle at the height `t` of the annulus. -/
def levelGerm (t : Icc (0 : ℝ) 1) :
    circleHalo.top.Germ annulusHalo.Y (annulusHalo.emb.toFun ∘ fun z : Circle => (z, t)) :=
  cylEndGerm t

/-- The germ at the height `t` is the translation by `t`. -/
theorem levelGerm_apply (t : Icc (0 : ℝ) 1) (y : cylCat.M) (h : y ∈ (levelGerm t).nbhd.1) :
    (levelGerm t).toEmb.toFun ⟨y, h⟩ = raise t y := rfl

/-- The whole of `S¹ × ℝ`, as a neighbourhood of a manifold in it. -/
def ringNbhd {X : SmoothManifoldCat} (e : InteriorEmbedding X cylCat) : e.NbhdIndex :=
  ⟨⊤, subset_univ _, by
    simp only [Opens.coe_top, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- A diffeomorphism of `S¹ × ℝ`, as the germ of a map of halations. -/
def cylinderGerm (D : CylinderDiffeo) : InteriorEmbedding (cylCat.ofOpens ⊤) cylCat :=
  ⟨fun p => D p.1, Manifold.isSmoothEmbedding_prod_prod_of_contMDiffOn_leftInverse (by simp)
    (g := fun w => (⟨D.symm w, trivial⟩ : (⊤ : Opens cylCat.M))) isOpen_univ (fun _ => trivial)
    (D.contMDiff.comp contMDiff_subtype_val)
    ((ContMDiff.subtypeVal_comp_iff _ _).1 D.symm.contMDiff).contMDiffOn
    fun p => Subtype.ext (D.symm_apply_apply _),
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The squeeze of the height of `S¹ × ℝ` followed by the translation by `c`. -/
def squeezeUp (c : ℝ) : CylinderDiffeo :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (IntervalSqueeze.lineMap c)

/-- The annulus squeezed to half its height, as a germ of `S¹ × ℝ`. -/
def squeezeUpGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    annulusHalo.Germ cylCat (cylinderEmb.toFun ∘ Prod.map id (IntervalSqueeze.halfMap c)) :=
  ⟨ringNbhd _, cylinderGerm (squeezeUp c), fun _ =>
    Prod.ext rfl (IntervalSqueeze.coe_halfMap hc _).symm⟩

/-- The value of the germ of the squeezed annulus. -/
theorem squeezeUpGerm_apply (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) (y : cylCat.M)
    (h : y ∈ (squeezeUpGerm c hc).nbhd.1) :
    (squeezeUpGerm c hc).toEmb.toFun ⟨y, h⟩ = squeezeUp c y := rfl

/-- Maps of the annulus preserve its empty coorientation. -/
theorem preservesCoorientation_annulus {f : annulusCat.M → annulusCat.M}
    (χ : annulusHalo.Germ annulusHalo.Y (annulusHalo.emb.toFun ∘ f)) :
    χ.PreservesCoorientation := by
  intro x
  obtain ⟨_, hU, _, -, -, hb⟩ := annulusHalo.coorientation.exists_frame x
  obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
  obtain ⟨_, hU', _, -, -, hb'⟩ := annulusHalo.coorientation.exists_frame (f x)
  obtain ⟨b', -, hbo'⟩ := hb' (f x) (mem_of_mem_nhds hU')
  exact ⟨b, b', hbo, hbo', fun i => (Fin.cast cylinderEmb_codim i).elim0⟩

/-- A smooth closed embedding of the interval gives one of the annulus. -/
theorem isSmoothClosedEmbedding_annulus {τ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hτ : Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) (𝓡∂ 1) τ) :
    Bordism.IsSmoothClosedEmbedding annulusCat.I annulusCat.I
      (Prod.map id τ : annulusCat.M → annulusCat.M) := by
  have h : ContMDiff (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle) := contMDiff_id
  refine ⟨h.prodMap hτ.1, (h.prodMap hτ.1).continuous.isClosedEmbedding
    (Function.injective_id.prodMap hτ.2.1.injective), fun p => ?_⟩
  rw [mfderiv_prodMap (h.mdifferentiableAt (by simp)) (hτ.1.mdifferentiableAt (by simp)),
    mfderiv_id]
  exact Function.injective_id.prodMap (hτ.2.2 _)

/-- The bottom and the top of the annulus are joined by paths. -/
theorem joined_annulus (z : Circle) :
    Joined ((z, IdSquare.i₀) : Circle × Icc (0 : ℝ) 1) (z, IdSquare.i₁) :=
  ⟨⟨⟨fun t => (z, t), by fun_prop⟩, rfl, rfl⟩⟩

end AdditionalLemmas.HaloedAnnulus
