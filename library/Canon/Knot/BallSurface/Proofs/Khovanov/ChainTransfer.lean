/-
Equal maps on Khovanov homology from movies, read on chains of labelled states.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieHomology
import Canon.BarNatan.MovieMap.Proofs.Functoriality
import Canon.BarNatan.MovieMap.Proofs.StepValues
import Canon.Bridge.Proofs.BarNatan.CobordismValue
import Canon.Bridge.Proofs.BarNatan.KhovanovValue
import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.Bridge.Proofs.BarNatan.UpToSign
import Canon.Bridge.Proofs.ClarkMorrisonWalker.GaussianHomology
import Canon.Bridge.Proofs.LevineZemke.HeightParts

/-!
# Equal maps of movies, read on labelled states

If two movies between drawn records induce maps on Khovanov homology that agree up to sign, then
formal values of their cobordisms act on the cycles of labelled states in the same way up to sign
and boundaries.  Hence two cobordisms are told apart by one cycle of labelled states whose images
under the two formal values differ, in the strong sense that one bounds and the other does not.
Everything is done over the integers: a chain over the Gaussian integers is two integral ones,
and the formal maps have integral coefficients.

## Main results

* `TopologicalFour.BallSurfaces.eqOnHomology_of_homologyMap_eq`;
* `TopologicalFour.BallSurfaces.exists_homologyMap_ne_of_cycle`.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Movie toKob khovanovBracket khovanovTQFT GradedModuleCatB
  komToUndotted tqftComplex Cob3l toUndotted matToUndotted stateLabelling)
open Canon (LinkDiagram)
open Canon.BarNatan (toKobUpToSign UndottedCob dottedHomMap localToDotted)
open Canon.LinkHomology (EqOnHomology formalChains familyChains familyCoeff FormalFamily
  chainFamily khovanovDifferential KhovanovGenerator KhovanovLabel entryValue codeLabels heightPart
  heightPart_mem sum_heightPart khovanovDifferential_heightPart)
open Canon.LinkCobordism (drawnBracket)
open Canon.VirtualTangleDiagram (ofLinkDiagram)

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

/-! ### Labelled chains of formal sums -/

/-- Integral combinations of the labellings of the circles of each summand. -/
abbrev LabelFamily (M : Mat_ (UndottedCob ℤ 0)) : Type :=
  ∀ p : M.ι, ((M.X p).smoothing.Circle → KhovanovLabel) → ℤ

/-- A matrix of formal cobordisms acts on labellings by Khovanov's field theory. -/
def labelMap {M N : Mat_ (UndottedCob ℤ 0)} (x : M ⟶ N) : LabelFamily M →ₗ[ℤ] LabelFamily N :=
  LinearMap.pi fun q => ∑ p : M.ι,
    dottedHomMap ℤ _ _ (localToDotted _ _ (x p q).1) ∘ₗ LinearMap.proj p

theorem labelMap_apply {M N : Mat_ (UndottedCob ℤ 0)} (x : M ⟶ N) (v : LabelFamily M) (q : N.ι) :
    labelMap x v q = ∑ p : M.ι, dottedHomMap ℤ _ _ (localToDotted _ _ (x p q).1) (v p) := by
  simp [labelMap]

theorem labelMap_add {M N : Mat_ (UndottedCob ℤ 0)} (x y : M ⟶ N) :
    labelMap (x + y) = labelMap x + labelMap y := by
  refine LinearMap.ext fun v => funext fun q => ?_
  rw [LinearMap.add_apply, Pi.add_apply, labelMap_apply, labelMap_apply, labelMap_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  show dottedHomMap ℤ _ _ (localToDotted _ _ ((x p q).1 + (y p q).1)) _ = _
  simp

theorem labelMap_zsmul {M N : Mat_ (UndottedCob ℤ 0)} (k : ℤ) (x : M ⟶ N) :
    labelMap (k • x) = k • labelMap x :=
  map_zsmul (AddMonoidHom.mk' (fun x : M ⟶ N => labelMap x) labelMap_add) k x

theorem labelMap_comp {M N P : Mat_ (UndottedCob ℤ 0)} (x : M ⟶ N) (y : N ⟶ P) :
    labelMap (x ≫ y) = labelMap y ∘ₗ labelMap x := by
  refine LinearMap.ext fun v => funext fun q => ?_
  rw [LinearMap.comp_apply, labelMap_apply, labelMap_apply]
  have hsum : ∀ (s : Finset N.ι) (p : M.ι),
      dottedHomMap ℤ _ _ (localToDotted _ _ (∑ i ∈ s, x p i ≫ y i q).1) (v p) =
        ∑ i ∈ s, dottedHomMap ℤ _ _ (localToDotted _ _ (y i q).1)
          (dottedHomMap ℤ _ _ (localToDotted _ _ (x p i).1) (v p)) := by
    classical
    intro s p
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      show dottedHomMap ℤ _ _ (localToDotted _ _ 0) _ = 0
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      show dottedHomMap ℤ _ _ (localToDotted _ _
        (Canon.BarNatan.localComp (x p a).1 (y a q).1 + _)) _ = _
      rw [map_add, map_add, LinearMap.add_apply, Canon.BarNatan.localToDotted_comp,
        Canon.BarNatan.dottedHomMap_comp, LinearMap.comp_apply]
  refine (Finset.sum_congr rfl fun (p : M.ι) _ => (hsum Finset.univ p)).trans
    (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun i _ =>
    ((congrArg _ (labelMap_apply x v i)).trans (map_sum _ _ _)).symm

theorem labelMap_id (M : Mat_ (UndottedCob ℤ 0)) : labelMap (𝟙 M) = LinearMap.id := by
  classical
  refine LinearMap.ext fun v => funext fun q => ?_
  rw [labelMap_apply, Finset.sum_eq_single q]
  · rw [Mat_.id_apply_self]
    show dottedHomMap ℤ _ _ (localToDotted _ _ (Canon.BarNatan.localClass _
      (Canon.BarNatan.Cobordism.id _))) _ = _
    rw [Canon.BarNatan.localToDotted_localClass, Canon.BarNatan.dottedHomMap_localClass]
    exact LinearMap.congr_fun (Canon.BarNatan.cobordismMap_id (k := ℤ) _) _
  · intro p _ hp
    rw [Mat_.id_apply_of_ne _ _ _ hp]
    show dottedHomMap ℤ _ _ (localToDotted _ _ 0) _ = 0
    simp
  · simp

/-- Inverse matrices act inversely on labellings. -/
theorem labelMap_labelMap {M N : Mat_ (UndottedCob ℤ 0)} {x : M ⟶ N} {y : N ⟶ M}
    (h : x ≫ y = 𝟙 M) (v : LabelFamily M) : labelMap y (labelMap x v) = v :=
  (LinearMap.congr_fun ((labelMap_comp x y).symm.trans ((congrArg labelMap h).trans
    (labelMap_id M))) v)

/-- A map homotopic to a multiple of a renamed one acts on cycles of labellings as that multiple,
up to boundaries. -/
theorem labelMap_of_homotopy {K L K' L' : CochainComplex (Mat_ (UndottedCob ℤ 0)) ℤ}
    {e : K ≅ K'} {e' : L ≅ L'} {g : K ⟶ L} {ψ : K' ⟶ L'} {σ : ℤ}
    (H : Homotopy g (σ • (e.hom ≫ ψ ≫ e'.inv))) {q : ℤ} {w : LabelFamily (K.X (q + 1))}
    (hw : labelMap (K.d (q + 1) (q + 1 + 1)) w = 0) :
    labelMap (g.f (q + 1) ≫ e'.hom.f (q + 1)) w =
      labelMap (L'.d q (q + 1)) (labelMap (H.hom (q + 1) q ≫ e'.hom.f q) w) +
        σ • labelMap (ψ.f (q + 1)) (labelMap (e.hom.f (q + 1)) w) := by
  rw [H.comm (q + 1), dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (q + 1) (q + 1 + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl), Preadditive.add_comp,
    Preadditive.add_comp, labelMap_add, labelMap_add, LinearMap.add_apply, LinearMap.add_apply,
    Category.assoc, labelMap_comp, LinearMap.comp_apply, hw, map_zero, zero_add, Category.assoc,
    ← e'.hom.comm q (q + 1), ← Category.assoc, labelMap_comp, LinearMap.comp_apply,
    HomologicalComplex.zsmul_f_apply, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
    Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id, labelMap_zsmul,
    LinearMap.smul_apply, labelMap_comp (e.hom.f (q + 1)), LinearMap.comp_apply]

/-- The summand of Khovanov's chains at `p`. -/
abbrev summand (M : Mat_ (Cob3l 0)) (p : M.ι) : ModuleCat.{0} ℤ :=
  (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).obj (M.X p)

/-- Khovanov's chains of a formal sum, as in `BarNatan.tqftComplex`. -/
abbrev chainSum : Mat_ (Cob3l 0) ⥤ ModuleCat.{0} ℤ :=
  Mat_.lift (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget)

/-- A finite sum of module maps is evaluated summand by summand. -/
theorem hom_finsetSum_apply {A B : ModuleCat.{0} ℤ} {ι : Type} [Fintype ι] (g : ι → (A ⟶ B))
    (v : A) : (∑ i, g i).hom v = ∑ i, (g i).hom v := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- **Khovanov's chains as labellings**: a set of loops is their labelling by `x`. -/
def labels (M : Mat_ (Cob3l 0)) : chainSum.obj M →+ LabelFamily (matToUndotted.obj M) where
  toFun v p x := (Limits.biproduct.π (summand M) p).hom v ((stateLabelling _).symm x)
  map_zero' := funext fun (p : M.ι) => funext fun _ =>
    congrFun (map_zero (Limits.biproduct.π (summand M) p).hom) _
  map_add' v w := funext fun (p : M.ι) => funext fun _ =>
    congrFun (map_add (Limits.biproduct.π (summand M) p).hom v w) _

/-- **Naturality.** -/
theorem labels_map {M N : Mat_ (Cob3l 0)} (f : M ⟶ N) (v : chainSum.obj M) :
    labelMap (matToUndotted.map f) (labels M v) = labels N (chainSum.map f v) := by
  funext q x
  have h : chainSum.map f ≫ Limits.biproduct.π (summand N) q =
      ∑ p : M.ι, Limits.biproduct.π (summand M) p ≫
        (khovanovTQFT ⋙ BarNatan.GradedModuleCatB.forget).map (f p q) :=
    (Limits.biproduct.matrix_π _ _).trans Limits.biproduct.desc_eq
  have e' := congrFun (congr($(h).hom v).trans (hom_finsetSum_apply _ v))
    ((stateLabelling _).symm x)
  refine Eq.trans ?_ e'.symm
  refine (congrFun (labelMap_apply _ _ q) x).trans ?_
  refine ((Finset.sum_apply (a := x) _ _).trans
    (Finset.sum_congr rfl fun (p : M.ι) _ => ?_)).trans
    (map_sum (Pi.evalAddMonoidHom (fun _ => ℤ) ((stateLabelling _).symm x)) _ _).symm
  refine Eq.trans ?_ (BarNatan.khovanovFunctor_map_apply (f p q) _ _).symm
  exact (congrArg _ ((stateLabelling _).apply_symm_apply x)).symm

/-- Labellings lose nothing. -/
theorem labels_bijective (M : Mat_ (Cob3l 0)) : Function.Bijective (labels M) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · refine (congr($(Limits.biproduct.total (f := summand M)).hom v)).symm.trans ?_
    refine (hom_finsetSum_apply _ v).trans (Finset.sum_eq_zero fun p _ => ?_)
    refine (congrArg (Limits.biproduct.ι (summand M) p).hom
      (show (Limits.biproduct.π (summand M) p).hom v = 0 from funext fun S => ?_)).trans
        (map_zero _)
    have h := congrFun (congrFun hv p) (stateLabelling _ S)
    exact (congrArg ((Limits.biproduct.π (summand M) p).hom v)
      ((stateLabelling _).symm_apply_apply S)).symm.trans h
  · refine ⟨∑ p : M.ι, Limits.biproduct.ι (summand M) p (fun S => w p (stateLabelling _ S)),
      funext fun (q : M.ι) => funext fun x => ?_⟩
    refine (congrFun ((map_sum (Limits.biproduct.π (summand M) q).hom _ _).trans
      (Finset.sum_eq_single q ?_ ?_)) _).trans ?_
    · exact fun p _ hp => congr($(Limits.biproduct.ι_π_ne (summand M) hp).hom
        (fun S => w p (stateLabelling _ S)))
    · exact fun h => absurd (Finset.mem_univ _) h
    · refine (congrFun (congr($(Limits.biproduct.ι_π_self (summand M) q).hom
        (fun S => w q (stateLabelling _ S)))) _).trans ?_
      exact congrArg (w q) ((stateLabelling _).apply_symm_apply x)

/-! ### Labellings of the bracket of a diagram as Khovanov's chains -/

section layer

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {r r' : ℤ}

variable (hD r) in
/-- The combinations of labellings in one height as chains, signed by the pairs of crossings. -/
def layerChains : LabelFamily (((ofLinkDiagram D).bracket ℤ hD).X r) →ₗ[ℤ]
    (KhovanovGenerator D.toUnorientedDiagram → ℤ) :=
  { toFun := fun w g => if h : g.homologicalDegree = r then
      (-1) ^ g.state.card.choose 2 *
        w (⟨g.state, h⟩ : (ofLinkDiagram D).Layer r) (codeLabels hD g.state g.label) else 0
    map_add' := fun v w => funext fun g => by
      by_cases h : g.homologicalDegree = r
      · simp only [Pi.add_apply, dif_pos h]; exact mul_add _ _ _
      · simp only [Pi.add_apply, dif_neg h, add_zero]
    map_smul' := fun c w => funext fun g => by
      by_cases h : g.homologicalDegree = r
      · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply, smul_eq_mul]
        exact mul_left_comm _ _ _
      · simp only [Pi.smul_apply, dif_neg h, smul_zero] }

theorem layerChains_apply (w : LabelFamily (((ofLinkDiagram D).bracket ℤ hD).X r))
    (B : (ofLinkDiagram D).Layer r)
    (x : D.Circle (Canon.LinkHomology.layerState B) → KhovanovLabel) :
    layerChains hD r w ⟨Canon.LinkHomology.layerState B, x⟩ =
      (-1) ^ (Canon.LinkHomology.layerState B).card.choose 2 * w B (codeLabels hD _ x) :=
  dif_pos B.2

theorem layerChains_eq_zero (w : LabelFamily (((ofLinkDiagram D).bracket ℤ hD).X r))
    {g : KhovanovGenerator D.toUnorientedDiagram} (h : g.homologicalDegree ≠ r) :
    layerChains hD r w g = 0 :=
  dif_neg h

theorem layerChains_injective : Function.Injective (layerChains hD r) :=
  (injective_iff_map_eq_zero _).2 fun w hw => funext fun B => funext fun l => by
    obtain ⟨x, rfl⟩ := (codeLabels hD (Canon.LinkHomology.layerState B)).surjective l
    have e := (layerChains_apply w B x).symm.trans (congrFun hw _)
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (by norm_num))

theorem exists_layerChains_eq {z : KhovanovGenerator D.toUnorientedDiagram → ℤ}
    (hz : z ∈ Canon.LinkHomology.heightChains ℤ D r) :
    ∃ w, layerChains hD r w = z := by
  refine ⟨fun B l => (-1) ^ (Canon.LinkHomology.layerState B).card.choose 2 *
    z ⟨Canon.LinkHomology.layerState B, (codeLabels hD _).symm l⟩, funext fun g => ?_⟩
  by_cases h : g.homologicalDegree = r
  · obtain ⟨B, x⟩ := g
    refine (layerChains_apply _ ⟨B, h⟩ x).trans ?_
    show _ * (_ * z ⟨B, (codeLabels hD B).symm (codeLabels hD B x)⟩) = _
    rw [Equiv.symm_apply_apply, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  · rw [layerChains_eq_zero _ h, hz g h]

/-- A family that leads from the height `r` to `r'` alone acts as its entry there. -/
theorem familyChains_layerChains (f : FormalFamily hD hD')
    (hf : ∀ r'', r'' ≠ r' → f r r'' = 0)
    (w : LabelFamily (((ofLinkDiagram D).bracket ℤ hD).X r)) :
    familyChains ℤ f (layerChains hD r w) = layerChains hD' r' (labelMap (f r r') w) := by
  classical
  funext g'
  have hsum : familyChains ℤ f (layerChains hD r w) g' =
      ∑ g, familyCoeff f g g' * layerChains hD r w g := rfl
  rw [hsum, Canon.LinkHomology.sum_generators_layer r _ fun g hg => by
    rw [layerChains_eq_zero w hg, mul_zero]]
  by_cases hg' : g'.homologicalDegree = r'
  swap
  · rw [layerChains_eq_zero _ hg']
    refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun x _ => ?_
    rw [Canon.LinkHomology.familyCoeff_eq_zero f, zero_mul]
    obtain ⟨B, rfl⟩ := B
    exact hf _ hg'
  obtain ⟨B', y⟩ := g'
  refine Eq.trans ?_ ((layerChains_apply _ ⟨B', hg'⟩ y).trans (congrArg (_ * ·)
    ((congrFun (labelMap_apply (f r r') w _) _).trans (Finset.sum_apply _ _ _)))).symm
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  refine Finset.sum_congr rfl fun B _ => ?_
  have hlin : dottedHomMap ℤ _ _ (localToDotted _ _ (f r r' B ⟨B', hg'⟩).1) (w B)
      (codeLabels hD' B' y) = ∑ x, w B (codeLabels hD _ x) *
        entryValue (hD := hD) (hD' := hD') (f r r' B ⟨B', hg'⟩) x y := by
    conv_lhs => rw [← Finset.univ_sum_single (w B)]
    refine (congrFun (map_sum _ _ _) _).trans ((Finset.sum_apply _ _ _).trans ?_)
    refine ((codeLabels hD (Canon.LinkHomology.layerState B)).sum_comp _).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (Pi.single (codeLabels hD _ x) (w B (codeLabels hD _ x)) :
        (_ → KhovanovLabel) → ℤ) = w B (codeLabels hD _ x) • Pi.single (codeLabels hD _ x) 1 := by
      rw [← Pi.single_smul]; simp
    exact (congrArg (fun u => dottedHomMap ℤ _ _ _ u _) e).trans
      (congrFun (map_zsmul _ _ _) _)
  refine Eq.trans ?_ (congrArg (_ * ·) hlin).symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [layerChains_apply]
  refine (congrArg (· * _) (Canon.LinkHomology.familyCoeff_layer f B ⟨B', hg'⟩ x y)).trans ?_
  rw [pow_add]
  have h : ((-1 : ℤ) ^ (Canon.LinkHomology.layerState B).card.choose 2) *
      (-1) ^ (Canon.LinkHomology.layerState B).card.choose 2 = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination ((-1 : ℤ) ^ B'.card.choose 2 * w B (codeLabels hD _ x) *
    entryValue (hD := hD) (hD' := hD') (f r r' B ⟨B', hg'⟩) x y) * h

/-- The Khovanov differential in one height is the value of the differential of the bracket. -/
theorem khovanovDifferential_layerChains (hP : D.IsPlanar) (h : r + 1 = r')
    (w : LabelFamily (((ofLinkDiagram D).bracket ℤ hD).X r)) :
    khovanovDifferential ℤ D (layerChains hD r w) =
      layerChains hD r' (labelMap (((ofLinkDiagram D).bracket ℤ hD).d r r') w) := by
  rw [← Canon.LinkHomology.familyChains_differential (hD := hD) hP]
  exact familyChains_layerChains _
    (fun r'' hr => ((ofLinkDiagram D).bracket ℤ hD).shape _ _ fun e => hr (e.symm.trans h)) w

/-- A formal map in one height is its value there. -/
theorem formalChains_layerChains
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD')
    (w : LabelFamily (((ofLinkDiagram D).bracket ℤ hD).X r)) :
    formalChains ℤ φ (layerChains hD r w) = layerChains hD' r (labelMap (φ.f r) w) := by
  refine (familyChains_layerChains _
    (fun r'' hr => Canon.LinkHomology.chainFamily_of_ne φ (Ne.symm hr)) w).trans ?_
  rw [Canon.LinkHomology.chainFamily_self]

end layer

/-! ### From homology to labelled states -/

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}

variable (X F so) in
/-- The bracket of a record is that of its drawn code in a way that induces the twisted
identification. -/
theorem exists_iso_twistedIso :
    ∃ e : komToUndotted.obj ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) ≅
        drawnBracket F.drawnDiagram,
    (toKobUpToSign ℤ).map e.hom = (BarNatan.twistedIso so X F).hom ∧
      (toKobUpToSign ℤ).map e.inv = (BarNatan.twistedIso so X F).inv := by
  have hδ := X.isLeftColouring_leftColour.isPieceLabelling F.isLeftColouring_leftColour
  let t := Canon.LinkHomology.twistHom F.toDrawing.isPlanar_ofLinkDiagram _ hδ
  have ht : t ≫ t = 𝟙 _ := by
    have h0 : (fun p => (X.leftColour p ^^ F.leftColour p) ^^ (X.leftColour p ^^ F.leftColour p)) =
        fun _ => false := funext fun p => Bool.xor_self _
    have h : (X.toCode.1.toLinkDiagram X.toCode.2).IsPieceLabelling fun _ => false :=
      ⟨fun _ => rfl, fun _ => rfl⟩
    refine (Canon.LinkHomology.twistHom_comp _ hδ hδ (h0 ▸ h)).trans ?_
    simp only [h0]
    exact Canon.LinkHomology.twistHom_false _ h
  exact ⟨X.bracketIso F.toDrawing.isPlanar_ofLinkDiagram (so X) ≪≫ ⟨t, t, ht, ht⟩,
    Functor.map_comp _ _ _, Functor.map_comp _ _ _⟩

/-- A chain in one height of a formal complex that is identified with a drawn bracket, as
labelled states of the drawn code. -/
def codeChains {K : BarNatan.Kom (Mat_ (Cob3l 0))}
    (e : komToUndotted.obj K ≅ drawnBracket F.drawnDiagram) (r : ℤ) :
    (tqftComplex K).X r →+
      (KhovanovGenerator (X.toCode.1.toLinkDiagram X.toCode.2).toUnorientedDiagram → ℤ) :=
  ((layerChains F.toDrawing.isPlanar_ofLinkDiagram r).comp
    (labelMap (e.hom.f r))).toAddMonoidHom.comp
      (labels (K.obj.X r))

variable {K : BarNatan.Kom (Mat_ (Cob3l 0))}
  {e : komToUndotted.obj K ≅ drawnBracket F.drawnDiagram}

theorem codeChains_injective (r : ℤ) : Function.Injective (codeChains e r) := by
  intro a b h
  have h' : labelMap (e.hom.f r) (labels _ a) =
      labelMap (e.hom.f r) (labels _ b) := layerChains_injective h
  have hi := HomologicalComplex.congr_hom e.hom_inv_id r
  exact (labels_bijective _).1 ((labelMap_labelMap hi _).symm.trans
    ((congrArg (labelMap (e.inv.f r)) h').trans (labelMap_labelMap hi _)))

theorem exists_codeChains_eq {r : ℤ}
    {z : KhovanovGenerator (X.toCode.1.toLinkDiagram X.toCode.2).toUnorientedDiagram → ℤ}
    (hz : z ∈ Canon.LinkHomology.heightChains ℤ (X.toCode.1.toLinkDiagram X.toCode.2) r) :
    ∃ a, codeChains e r a = z := by
  obtain ⟨w, rfl⟩ := exists_layerChains_eq (hD := F.toDrawing.isPlanar_ofLinkDiagram) hz
  obtain ⟨a, ha⟩ := (labels_bijective _).2 (labelMap (e.inv.f r) w)
  refine ⟨a, ?_⟩
  show layerChains _ r (labelMap (e.hom.f r) (labels _ a)) = _
  exact congrArg (layerChains _ r) ((congrArg _ ha).trans
    (labelMap_labelMap (HomologicalComplex.congr_hom e.inv_hom_id r) w))

theorem khovanovDifferential_codeChains (r : ℤ) (a : (tqftComplex K).X r) :
    khovanovDifferential ℤ _ (codeChains e r a) =
      codeChains e (r + 1) ((tqftComplex K).d r (r + 1) a) := by
  refine (khovanovDifferential_layerChains (Canon.LinkHomology.isPlanar_diagram F.drawnDiagram)
    rfl _).trans (congrArg (layerChains _ (r + 1)) ?_)
  show _ = labelMap (e.hom.f (r + 1)) (labels _ _)
  rw [← LinearMap.comp_apply, ← labelMap_comp, e.hom.comm r (r + 1),
    labelMap_comp, LinearMap.comp_apply]
  exact congrArg _ (labels_map (K.obj.d r (r + 1)) a)

/-- **The map of a movie on labelled states is a formal value**, up to one sign and boundaries. -/
theorem exists_sign_codeChains_map {m : Movie X Y}
    {e : komToUndotted.obj ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) ≅
      drawnBracket F.drawnDiagram}
    {e' : komToUndotted.obj ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))) ≅
      drawnBracket G.drawnDiagram}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {S : Knot.LinkCobordism F.link G.link} (hm : m.toKnot.Represents F J G S)
    {ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hψ : S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ))
    (hX : (toKobUpToSign ℤ).map e.hom = (BarNatan.twistedIso so X F).hom)
    (hY : (toKobUpToSign ℤ).map e'.inv = (BarNatan.twistedIso so Y G).inv) :
    ∃ σ : ℤˣ, ∀ (r : ℤ)
      (a : (tqftComplex
        ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)))).X r),
      (tqftComplex
        ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)))).d r (r + 1) a = 0 →
        codeChains e' r (((chainSum.mapHomologicalComplex _).map (m.map so).hom).f r a) -
            (σ : ℤ) • formalChains ℤ ψ (codeChains e r a) ∈
          LinearMap.range (khovanovDifferential ℤ (Y.toCode.1.toLinkDiagram Y.toCode.2)) := by
  obtain ⟨g, hg, he⟩ :=
    (BarNatan.stepValues_of_readings (so := so) BarNatan.hasReadings).movie m F J G S hm
  obtain rfl := Canon.LinkCobordism.IsFormalValue.eq hg hψ
  replace he : (toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) =
      (BarNatan.twistedIso so X F).hom ≫ (toKobUpToSign ℤ).map ψ ≫
        (BarNatan.twistedIso so Y G).inv := he
  rw [← hX, ← hY, ← Functor.map_comp, ← Functor.map_comp] at he
  obtain ⟨σ, ⟨H⟩⟩ : ∃ σ : ℤˣ, Nonempty (Homotopy (komToUndotted.map (m.map so))
      ((σ : ℤ) • (e.hom ≫ ψ ≫ e'.inv))) := by
    rcases (BarNatan.toKobUpToSign_map_eq_iff _ _).1 he with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  refine ⟨σ, fun r a ha => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  have hd : labelMap ((komToUndotted.obj
      ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)))).d (q + 1) (q + 1 + 1))
      (labels _ a) = 0 :=
    (labels_map
      (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.d (q + 1) (q + 1 + 1))
        a).trans
      ((congrArg _ ha).trans (map_zero _))
  have hf := labelMap_of_homotopy (e := e) (e' := e') H hd
  have key : codeChains e' (q + 1)
      (((chainSum.mapHomologicalComplex _).map (m.map so).hom).f (q + 1) a) =
      layerChains G.toDrawing.isPlanar_ofLinkDiagram (q + 1)
        (labelMap (((komToUndotted.map (m.map so)).f (q + 1)) ≫
          e'.hom.f (q + 1)) (labels _ a)) := by
    exact congrArg (layerChains _ (q + 1)) (((LinearMap.congr_fun (labelMap_comp _ _) _).trans
      (congrArg (labelMap _) (labels_map ((m.map so).hom.f (q + 1)) a))).symm)
  rw [key, hf, map_add, map_zsmul]
  show _ + (σ : ℤ) • _ - (σ : ℤ) • formalChains ℤ ψ (layerChains _ (q + 1) _) ∈ _
  rw [formalChains_layerChains]
  exact LinearMap.mem_range.2 ⟨_, (khovanovDifferential_layerChains
    (D := Y.toCode.1.toLinkDiagram Y.toCode.2) (hD := G.toDrawing.isPlanar_ofLinkDiagram)
    (Canon.LinkHomology.isPlanar_diagram G.drawnDiagram) rfl _).trans
      (add_sub_cancel_right _ _).symm⟩

/-- Chain maps that agree on homology up to an integral factor send cycles to chains that differ,
with that factor, by a boundary. -/
theorem exists_d_eq_sub_of_homologyMap_eq {K L : CochainComplex (ModuleCat.{0} ℤ) ℤ}
    {φ φ' : K ⟶ L} {η : ℤ} {q r : ℤ} (hqr : q + 1 = r)
    (h : ∀ x, HomologicalComplex.homologyMap φ r x = η • HomologicalComplex.homologyMap φ' r x)
    {y : K.X r} (hy : K.d r (r + 1) y = 0) :
    ∃ w, L.d q r w = φ.f r y - η • φ'.f r y := by
  obtain ⟨z, rfl⟩ := ClarkMorrisonWalker.exists_iCycles_eq hy
  have hπ : ∀ χ : K ⟶ L, HomologicalComplex.homologyMap χ r (K.homologyπ r z) =
      L.homologyπ r (HomologicalComplex.cyclesMap χ r z) := fun χ =>
    congr($(HomologicalComplex.homologyπ_naturality χ r).hom z)
  have hi : ∀ χ : K ⟶ L, L.iCycles r (HomologicalComplex.cyclesMap χ r z) =
      χ.f r (K.iCycles r z) := fun χ => congr($(HomologicalComplex.cyclesMap_i χ r).hom z)
  have e := h (K.homologyπ r z)
  rw [hπ, hπ, ← map_zsmul, ← sub_eq_zero, ← map_sub,
    ClarkMorrisonWalker.homologyπ_eq_zero_iff] at e
  rw [show r - 1 = q by omega] at e
  obtain ⟨w, hw⟩ := e
  exact ⟨w, by rw [hw, map_sub, map_zsmul, hi, hi]⟩

/-- Two congruences and a difference combine to a congruence. -/
theorem combine_signs {M : Type*} [AddCommGroup M] (a b p q : M) (σ σ' ε : ℤˣ) :
    (σ : ℤ) • (a - (ε : ℤ) • b) - ((σ : ℤ) • (a - (σ : ℤ) • p) -
      ((σ * ε : ℤˣ) : ℤ) • (b - (σ' : ℤ) • q)) = p - ((σ * ε * σ' : ℤˣ) : ℤ) • q := by
  have hs : ((σ : ℤ) * σ : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  push_cast
  simp only [smul_sub, smul_smul, hs, one_smul]
  abel

/-- The integral part of a Gaussian chain under a formal family is the family on that part. -/
theorem re_im_familyChains {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar} (f : FormalFamily hD hD')
    (v : KhovanovGenerator D.toUnorientedDiagram → GaussianInt) :
    (fun g => (familyChains GaussianInt f v g).re) = familyChains ℤ f (fun g => (v g).re) ∧
      (fun g => (familyChains GaussianInt f v g).im) = familyChains ℤ f (fun g => (v g).im) := by
  let re : GaussianInt →+ ℤ := AddMonoidHom.mk' Zsqrtd.re fun _ _ => Zsqrtd.re_add _ _
  let im : GaussianInt →+ ℤ := AddMonoidHom.mk' Zsqrtd.im fun _ _ => Zsqrtd.im_add _ _
  constructor <;> funext g <;> simp only [familyChains, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  · exact (map_sum re _ _).trans (Finset.sum_congr rfl fun i _ => by simp [re])
  · exact (map_sum im _ _).trans (Finset.sum_congr rfl fun i _ => by simp [im])

/-- **Equal maps of movies act equally on the cycles of labelled states**, up to one sign. -/
theorem eqOnHomology_of_homologyMap_eq {m m' : Movie X Y}
    {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {S S' : Knot.LinkCobordism F.link G.link} (hm : m.toKnot.Represents F J G S)
    (hm' : m'.toKnot.Represents F J' G S')
    {ψ ψ' : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hψ : S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ))
    (hψ' : S'.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ')) (ε : ℤˣ)
    (h : ∀ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
      (ε : ℤ) • m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) :
    ∃ η : ℤˣ, EqOnHomology GaussianInt (formalChains GaussianInt ψ)
      ((η : ℤ) • formalChains GaussianInt ψ') := by
  obtain ⟨e, he, -⟩ := exists_iso_twistedIso X F so
  obtain ⟨e', -, he'⟩ := exists_iso_twistedIso Y G so
  obtain ⟨σ, hσ⟩ := exists_sign_codeChains_map hm hψ he he'
  obtain ⟨σ', hσ'⟩ := exists_sign_codeChains_map hm' hψ' he he'
  set D := X.toCode.1.toLinkDiagram X.toCode.2
  set D' := Y.toCode.1.toLinkDiagram Y.toCode.2
  have hP : D.IsPlanar := Canon.LinkHomology.isPlanar_diagram F.drawnDiagram
  have hP' : D'.IsPlanar := Canon.LinkHomology.isPlanar_diagram G.drawnDiagram
  have hint : ∀ z, khovanovDifferential ℤ D z = 0 →
      formalChains ℤ ψ z - ((σ * ε * σ' : ℤˣ) : ℤ) • formalChains ℤ ψ' z ∈
        LinearMap.range (khovanovDifferential ℤ D') := by
    intro z hz
    rw [← sum_heightPart z, map_sum, map_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hd := khovanovDifferential_heightPart hP hz r
    obtain ⟨a, ha⟩ := exists_codeChains_eq (e := e)
      (heightPart_mem r z)
    rw [← ha, khovanovDifferential_codeChains, ← map_zero (codeChains e (r + 1))] at hd
    have hda := codeChains_injective _ hd
    let K := (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))
    obtain ⟨u, hu⟩ := exists_d_eq_sub_of_homologyMap_eq
      (K := tqftComplex ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))))
      (L := tqftComplex K)
      (φ := (chainSum.mapHomologicalComplex _).map (m.map so).hom)
      (φ' := (chainSum.mapHomologicalComplex _).map (m'.map so).hom) (η := (ε : ℤ))
      (q := r - 1) (sub_add_cancel r 1) (fun x => congr($(h r).hom x)) hda
    have e₁ := hσ r a hda
    have e₂ := hσ' r a hda
    have e₀ : codeChains e' r ((tqftComplex K).d (r - 1) r u) ∈
        LinearMap.range (khovanovDifferential ℤ D') := by
      obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
      obtain ⟨u', hu'⟩ : ∃ u' : (tqftComplex K).X q,
          (tqftComplex K).d q (q + 1) u' =
            (tqftComplex K).d (q + 1 - 1) (q + 1) u := by
        generalize hq : q + 1 - 1 = q' at u
        obtain rfl : q' = q := by omega
        exact ⟨u, rfl⟩
      rw [← hu']
      exact ⟨_, khovanovDifferential_codeChains q u'⟩
    rw [hu, map_sub, map_zsmul] at e₀
    rw [ha]  at e₁ e₂
    have := sub_mem (zsmul_mem e₀ (σ : ℤ))
      (sub_mem (zsmul_mem e₁ (σ : ℤ)) (zsmul_mem e₂ ((σ * ε : ℤˣ) : ℤ)))
    convert this using 1
    exact (combine_signs _ _ _ _ σ σ' ε).symm
  refine ⟨σ * ε * σ', fun v hv => ?_⟩
  obtain ⟨hre, him⟩ := re_im_familyChains (Knot.Frame.toDrawing F |>.isPlanar_ofLinkDiagram |>
    fun hD => ((ofLinkDiagram D).bracket ℤ hD).d) v
  rw [Canon.LinkHomology.familyChains_differential hP,
    Canon.LinkHomology.familyChains_differential hP, hv] at hre him
  obtain ⟨w₁, hw₁⟩ := hint _ hre.symm
  obtain ⟨w₂, hw₂⟩ := hint _ him.symm
  refine ⟨fun g => ⟨w₁ g, w₂ g⟩, funext fun g => Zsqrtd.ext ?_ ?_⟩
  · have e := re_im_familyChains
      (((ofLinkDiagram D').bracket ℤ G.toDrawing.isPlanar_ofLinkDiagram).d) fun g => ⟨w₁ g, w₂ g⟩
    rw [Canon.LinkHomology.familyChains_differential hP',
      Canon.LinkHomology.familyChains_differential hP'] at e
    refine (congrFun (e.1.trans hw₁) g).trans ?_
    simp only [LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, Zsqrtd.re_sub]
    rw [zsmul_eq_mul, zsmul_eq_mul]
    simp only [
      Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero,
      Int.cast_id]
    exact congrArg₂ (fun s t => s - ((σ * ε * σ' : ℤˣ) : ℤ) * t)
      (congrFun (re_im_familyChains _ v).1 g).symm
      (congrFun (re_im_familyChains _ v).1 g).symm
  · have e := re_im_familyChains
      (((ofLinkDiagram D').bracket ℤ G.toDrawing.isPlanar_ofLinkDiagram).d) fun g => ⟨w₁ g, w₂ g⟩
    rw [Canon.LinkHomology.familyChains_differential hP',
      Canon.LinkHomology.familyChains_differential hP'] at e
    refine (congrFun (e.2.trans hw₂) g).trans ?_
    simp only [LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, Zsqrtd.im_sub]
    rw [zsmul_eq_mul, zsmul_eq_mul]
    simp only [
      Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero,
      Int.cast_id]
    exact congrArg₂ (fun s t => s - ((σ * ε * σ' : ℤˣ) : ℤ) * t)
      (congrFun (re_im_familyChains _ v).2 g).symm
      (congrFun (re_im_familyChains _ v).2 g).symm

/-- **Two movies are told apart by one cycle of labelled states** whose image under the formal
value of the second cobordism bounds while that under the first does not. -/
theorem exists_homologyMap_ne_of_cycle {m m' : Movie X Y}
    {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {S S' : Knot.LinkCobordism F.link G.link} (hm : m.toKnot.Represents F J G S)
    (hm' : m'.toKnot.Represents F J' G S')
    {ψ ψ' : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hψ : S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ))
    (hψ' : S'.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ'))
    {v : Canon.LinkHomology.Chains GaussianInt (X.toCode.1.toLinkDiagram X.toCode.2)}
    (hv : khovanovDifferential GaussianInt _ v = 0)
    (hne : formalChains GaussianInt ψ v ∉ LinearMap.range (khovanovDifferential GaussianInt
      (Y.toCode.1.toLinkDiagram Y.toCode.2)))
    (hzero : formalChains GaussianInt ψ' v ∈ LinearMap.range (khovanovDifferential GaussianInt
      (Y.toCode.1.toLinkDiagram Y.toCode.2))) :
    (∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
      m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
    ∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
      -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  have key : ∀ ε : ℤˣ, ¬ ∀ i : ℤ,
      m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
        (ε : ℤ) • m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i :=
    fun ε h => by
      obtain ⟨η, hη⟩ := eqOnHomology_of_homologyMap_eq hm hm' hψ hψ' ε h
      have e := add_mem (hη v hv) (zsmul_mem hzero (η : ℤ))
      rw [LinearMap.smul_apply, sub_add_cancel] at e
      exact hne e
  exact ⟨not_forall.1 fun h => key 1 fun i => by simpa using h i,
    not_forall.1 fun h => key (-1) fun i => by simpa using h i⟩

end TopologicalFour.BallSurfaces
