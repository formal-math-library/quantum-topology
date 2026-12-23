import Canon.Lemmas.AffineGroup.Torsor.ColimitDescent
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# Torsors on an affine scheme times a filtered colimit

Let `Y` be an affine scheme over a field, `G = Spec H` a smooth affine group and `B` a filtered
colimit of algebras `B_j`.  As `O(Y) ⊗ B` is the colimit of the `O(Y) ⊗ B_j`, a torsor on
`Y × Spec B` comes from a stage, two maps from one over `B` to torsors at a stage factor through
a later stage, and two maps between stages that agree over `B` agree later.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_stage`
* `AlgebraicGeometry.SchemeTorsor.exists_stage_cospan`
* `AlgebraicGeometry.SchemeTorsor.exists_stage_eq`
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open HopfAlgebra (AffineTorsor)
open scoped TensorProduct

namespace CommAlgCat

variable {k : Type u} [CommRing k] (O : Type u) [CommRing O] [Algebra k O]

/-- The tensor product with a fixed algebra. -/
def tensorFunctor : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj R := CommAlgCat.of k (O ⊗[k] R)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k O) f.hom)
  map_id _ := CommAlgCat.hom_ext (Algebra.TensorProduct.map_id)
  map_comp f g := CommAlgCat.hom_ext
    (Algebra.TensorProduct.map_comp (AlgHom.id k O) (AlgHom.id k O) g.hom f.hom)

variable {J : Type w} [Category.{u} J] [IsFiltered J] {F : J ⥤ CommAlgCat.{u} k} {c : Cocone F}

/-- **The tensor product with a fixed algebra preserves filtered colimits of algebras.** -/
theorem nonempty_isColimit_tensor (hc : IsColimit c) :
    Nonempty (IsColimit ((tensorFunctor O).mapCocone c)) := by
  have := IsFiltered.isConnected J
  obtain ⟨i⟩ := IsFiltered.nonempty (C := J)
  let inl (R : CommAlgCat.{u} k) : CommAlgCat.of k O ⟶ (tensorFunctor O).obj R :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let inr : 𝟭 (CommAlgCat.{u} k) ⟶ tensorFunctor O :=
    { app := fun R => CommAlgCat.ofHom Algebra.TensorProduct.includeRight
      naturality := fun R S f => CommAlgCat.hom_ext (AlgHom.ext fun x => by simp [tensorFunctor]) }
  have inl_map : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S),
      inl R ≫ (tensorFunctor O).map f = inl S := fun f =>
    CommAlgCat.hom_ext (AlgHom.ext fun x => by simp [tensorFunctor, inl])
  have hO : ∀ (s : Cocone (F ⋙ tensorFunctor O)) (j j' : J),
      inl _ ≫ s.ι.app j = inl _ ≫ s.ι.app j' := fun s =>
    constant_of_preserves_morphisms (fun j => inl (F.obj j) ≫ s.ι.app j) fun a b f => by
      show _ = inl (F.obj b) ≫ s.ι.app b
      rw [← inl_map (F.map f), Category.assoc, ← Functor.comp_map, s.w]
  let dR (s : Cocone (F ⋙ tensorFunctor O)) : c.pt ⟶ s.pt :=
    hc.desc { pt := s.pt, ι := Functor.whiskerLeft F inr ≫ s.ι }
  have hdR : ∀ s j, c.ι.app j ≫ dR s = inr.app (F.obj j) ≫ s.ι.app j := fun s j => hc.fac _ j
  refine ⟨{
    desc := fun s => CommAlgCat.ofHom (Algebra.TensorProduct.lift (inl (F.obj i) ≫ s.ι.app i).hom
      (dR s).hom fun _ _ => Commute.all _ _)
    fac := fun s j => CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_)
    uniq := fun s m hm => CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_) }⟩
  · refine AlgHom.ext fun x => ?_
    refine Eq.trans ?_ (congr(CommAlgCat.Hom.hom $(hO s i j) x))
    simp [tensorFunctor, inl]
  · refine AlgHom.ext fun x => ?_
    refine Eq.trans ?_ (congr(CommAlgCat.Hom.hom $(hdR s j) x))
    simp [tensorFunctor, inl, inr, ← Algebra.TensorProduct.one_def]
  · refine AlgHom.ext fun x => ?_
    have h := congr(CommAlgCat.Hom.hom
      $(((reassoc_of% inl_map (c.ι.app i)) m).symm) x)
    have h' := congr(CommAlgCat.Hom.hom $(congrArg (inl (F.obj i) ≫ ·) (hm i)) x)
    refine (h.trans h').trans ?_
    show _ = Algebra.TensorProduct.lift (inl (F.obj i) ≫ s.ι.app i).hom (dR s).hom
      (fun _ _ => Commute.all _ _) (x ⊗ₜ[k] (1 : c.pt))
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · have h : inr.app c.pt ≫ m = dR s := hc.hom_ext fun j => by
      rw [hdR, ← hm j, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ m) (inr.naturality (c.ι.app j))
    refine AlgHom.ext fun x => ?_
    have hx := congr(CommAlgCat.Hom.hom $h x)
    simp [tensorFunctor, inr] at hx ⊢
    exact hx

end CommAlgCat

namespace AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  (Y : Over (Spec (CommRingCat.of k)))

/-- The map of the products of `Y` with the spectra of a map of algebras. -/
abbrev stageMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    Y ⊗ (algSpec (CommRingCat.of k)).obj (op S) ⟶ Y ⊗ (algSpec (CommRingCat.of k)).obj (op R) :=
  Y ◁ (algSpec (CommRingCat.of k)).map f.op

/-- Affine charts of the products of an affine scheme with the spectra of algebras. -/
structure StageCharts where
  /-- The functions on `Y`. -/
  O : CommAlgCat.{u} k
  /-- The chart. -/
  chart : ∀ R : CommAlgCat.{u} k,
    (Spec (.of ((CommAlgCat.tensorFunctor O).obj R))).asOver (Spec (.of k)) ⟶
      Y ⊗ (algSpec (CommRingCat.of k)).obj (op R)
  /-- The charts are isomorphisms. -/
  isIso_chart : ∀ R, IsIso (chart R)
  /-- The charts are natural. -/
  naturality : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S),
    algHomEquivSpec ((CommAlgCat.tensorFunctor O).map f).hom ≫ chart R = chart S ≫ stageMap Y f

attribute [local instance] StageCharts.isIso_chart

/-- The first factor of the spectrum of a tensor product. -/
def tensorFst (O : Type u) [CommRing O] [Algebra k O] (R : CommAlgCat.{u} k) :
    (Spec (.of ((CommAlgCat.tensorFunctor O).obj R))).asOver (Spec (.of k)) ⟶
      (Spec (.of O)).asOver (Spec (.of k)) :=
  algHomEquivSpec (Algebra.TensorProduct.includeLeft : O →ₐ[k] O ⊗[k] R)

/-- The second factor of the spectrum of a tensor product. -/
def tensorSnd (O : Type u) [CommRing O] [Algebra k O] (R : CommAlgCat.{u} k) :
    (Spec (.of ((CommAlgCat.tensorFunctor O).obj R))).asOver (Spec (.of k)) ⟶
      (algSpec (CommRingCat.of k)).obj (op R) :=
  algHomEquivSpec (Algebra.TensorProduct.includeRight : R →ₐ[k] O ⊗[k] R)

omit [Algebra.FinitePresentation k H] in
/-- The first factor is natural. -/
theorem map_tensorFst (O : Type u) [CommRing O] [Algebra k O] {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) :
    algHomEquivSpec ((CommAlgCat.tensorFunctor O).map f).hom ≫ tensorFst O R = tensorFst O S := by
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun x => ?_))
  show Algebra.TensorProduct.map (AlgHom.id k O) f.hom (x ⊗ₜ[k] (1 : R)) = x ⊗ₜ[k] (1 : S)
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl

omit [Algebra.FinitePresentation k H] in
/-- The spectrum of a map of algebras as a map over the base. -/
theorem algSpec_map_eq {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((algSpec (CommRingCat.of k)).map f.op : (Spec (.of S)).asOver (Spec (.of k)) ⟶
      (Spec (.of R)).asOver (Spec (.of k))) = algHomEquivSpec f.hom :=
  Over.OverMorphism.ext rfl

omit [Algebra.FinitePresentation k H] in
/-- The second factor is natural. -/
theorem map_tensorSnd (O : Type u) [CommRing O] [Algebra k O] {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) :
    algHomEquivSpec ((CommAlgCat.tensorFunctor O).map f).hom ≫ tensorSnd O R =
      tensorSnd O S ≫ (algSpec (CommRingCat.of k)).map f.op := by
  have h : ((CommAlgCat.tensorFunctor O).map f).hom.comp
      (Algebra.TensorProduct.includeRight : R →ₐ[k] O ⊗[k] R) =
        (Algebra.TensorProduct.includeRight : S →ₐ[k] O ⊗[k] S).comp f.hom :=
    AlgHom.ext fun x => Algebra.TensorProduct.map_tmul _ _ (1 : O) x
  rw [algSpec_map_eq]
  exact (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec h).trans (algHomEquivSpec_comp _ _))

/-- An affine chart of `Y` gives charts of its products with spectra. -/
theorem nonempty_stageCharts_of_isIso {O : Type u} [CommRing O] [Algebra k O]
    (σ : (Spec (.of O)).asOver (Spec (.of k)) ⟶ Y) [IsIso σ] : Nonempty (StageCharts Y) := by
  refine ⟨⟨CommAlgCat.of k O, fun R => lift (tensorFst O R ≫ σ) (tensorSnd O R), fun R => ?_,
    fun {R S} f => ?_⟩⟩
  · have : lift (tensorFst O R ≫ σ) (tensorSnd O R) =
        (specTensorIso O R).hom ≫ σ ▷ (Spec (.of R)).asOver (Spec (.of k)) :=
      (congrArg (· ≫ σ ▷ _) (show lift (tensorFst O R) (tensorSnd O R) =
        (specTensorIso O R).hom from rfl)).symm.trans (lift_whiskerRight _ _ _) |>.symm
    rw [this]
    exact (specTensorIso O R ≪≫ whiskerRightIso (asIso σ) _).isIso_hom
  · rw [comp_lift, lift_whiskerLeft]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, lift_fst, ← Category.assoc]
      exact congrArg (· ≫ σ) (map_tensorFst O f)
    · rw [lift_snd, lift_snd]
      exact map_tensorSnd O f

/-- An affine scheme has such charts. -/
theorem nonempty_stageCharts [IsAffine Y.left] : Nonempty (StageCharts Y) := by
  let φ : k →+* Γ(Y.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appTop).hom
  let _ := φ.toAlgebra
  have hY : Spec.map (CommRingCat.ofHom (algebraMap k Γ(Y.left, ⊤))) =
      Y.left.isoSpec.inv ≫ Y.hom := by
    rw [RingHom.algebraMap_toAlgebra, Iso.eq_inv_comp]
    change Y.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ Y.hom.appTop) = _
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let σ : (Spec (.of Γ(Y.left, ⊤))).asOver (Spec (.of k)) ⟶ Y :=
    Over.homMk Y.left.isoSpec.inv hY.symm
  have : IsIso σ := by
    have : IsIso ((Over.forget _).map σ) := inferInstanceAs (IsIso Y.left.isoSpec.inv)
    exact isIso_of_reflects_iso _ (Over.forget _)
  exact nonempty_stageCharts_of_isIso Y σ

variable {Y} [IsAffine Y.left] {J : Type w} [Category.{u} J] [IsFiltered J]
  [EssentiallySmall.{u} J] {F : J ⥤ CommAlgCat.{u} k} {c : Cocone F}

/-- **A torsor on an affine scheme times a filtered colimit comes from a stage.** -/
theorem exists_stage [Algebra.Smooth k H] (hc : IsColimit c)
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op c.pt))) :
    ∃ (j : J) (P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op (F.obj j)))),
      Nonempty (MapOver (stageMap Y (c.ι.app j)) P P') := by
  obtain ⟨u⟩ := nonempty_stageCharts Y
  obtain ⟨r⟩ := exists_affineRestriction P (u.chart c.pt)
  obtain ⟨hG⟩ := CommAlgCat.nonempty_isColimit_tensor u.O hc
  obtain ⟨j, T, ⟨a⟩⟩ := AffineTorsor.exists_stage hG r.torsor
  obtain ⟨P', r', rfl⟩ := exists_affineRestriction_torsor_eq (j := u.chart (F.obj j)) T
  obtain ⟨e, -⟩ := r'.exists_mapOver r a (u.naturality (c.ι.app j))
  exact ⟨j, P', ⟨e⟩⟩

/-- **Two maps to torsors at a stage factor through a later stage.** -/
theorem exists_stage_cospan (hc : IsColimit c) {i : J}
    {P Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op (F.obj i)))}
    {X : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op c.pt))}
    (h : MapOver (stageMap Y (c.ι.app i)) X P) (h' : MapOver (stageMap Y (c.ι.app i)) X Q) :
    ∃ (j : J) (f : i ⟶ j) (X' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (Y ⊗ (algSpec (CommRingCat.of k)).obj (op (F.obj j))))
      (g : MapOver (stageMap Y (F.map f)) X' P) (g' : MapOver (stageMap Y (F.map f)) X' Q)
      (t : MapOver (stageMap Y (c.ι.app j)) X X'),
      t.hom ≫ g.hom = h.hom ∧ t.hom ≫ g'.hom = h'.hom := by
  obtain ⟨u⟩ := nonempty_stageCharts Y
  obtain ⟨rX⟩ := exists_affineRestriction X (u.chart c.pt)
  obtain ⟨rP⟩ := exists_affineRestriction P (u.chart (F.obj i))
  obtain ⟨rQ⟩ := exists_affineRestriction Q (u.chart (F.obj i))
  obtain ⟨hG⟩ := CommAlgCat.nonempty_isColimit_tensor u.O hc
  obtain ⟨a, ha⟩ := rP.exists_hom rX h (u.naturality (c.ι.app i))
  obtain ⟨a', ha'⟩ := rQ.exists_hom rX h' (u.naturality (c.ι.app i))
  obtain ⟨j, f, T, b, b', τ, hb, hb'⟩ := AffineTorsor.Hom.exists_stage_cospan hG a a'
  obtain ⟨X', r, rfl⟩ := exists_affineRestriction_torsor_eq (j := u.chart (F.obj j)) T
  obtain ⟨g, hg⟩ := rP.exists_mapOver r b (u.naturality (F.map f))
  obtain ⟨g', hg'⟩ := rQ.exists_mapOver r b' (u.naturality (F.map f))
  obtain ⟨t, ht⟩ := r.exists_mapOver rX τ (u.naturality (c.ι.app j))
  have := rX.isIso_point
  refine ⟨j, f, X', g, g', t, ?_, ?_⟩
  · rw [← cancel_epi rX.point, ← ha, ← hb, algHomEquivSpec_comp_assoc, hg, reassoc_of% ht]
  · rw [← cancel_epi rX.point, ← ha', ← hb', algHomEquivSpec_comp_assoc, hg', reassoc_of% ht]

/-- **Two maps between stages that agree over the colimit agree at a later stage.** -/
theorem exists_stage_eq (hc : IsColimit c) {i j : J} {f : i ⟶ j}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op (F.obj i)))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op (F.obj j)))}
    (g g' : MapOver (stageMap Y (F.map f)) Q P)
    {X : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op c.pt))}
    (t : MapOver (stageMap Y (c.ι.app j)) X Q) (h : t.hom ≫ g.hom = t.hom ≫ g'.hom) :
    ∃ (l : J) (v : j ⟶ l), ∀ {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (Y ⊗ (algSpec (CommRingCat.of k)).obj (op (F.obj l)))}
      (m : MapOver (stageMap Y (F.map v)) Q' Q), m.hom ≫ g.hom = m.hom ≫ g'.hom := by
  obtain ⟨u⟩ := nonempty_stageCharts Y
  obtain ⟨rX⟩ := exists_affineRestriction X (u.chart c.pt)
  obtain ⟨rP⟩ := exists_affineRestriction P (u.chart (F.obj i))
  obtain ⟨rQ⟩ := exists_affineRestriction Q (u.chart (F.obj j))
  obtain ⟨hG⟩ := CommAlgCat.nonempty_isColimit_tensor u.O hc
  obtain ⟨a, ha⟩ := rP.exists_hom rQ g (u.naturality (F.map f))
  obtain ⟨a', ha'⟩ := rP.exists_hom rQ g' (u.naturality (F.map f))
  obtain ⟨τ, hτ⟩ := rQ.exists_hom rX t (u.naturality (c.ι.app j))
  have hw : ∀ x, ((CommAlgCat.tensorFunctor u.O).map (c.ι.app i)).hom x =
      ((CommAlgCat.tensorFunctor u.O).map (c.ι.app j)).hom
        (((CommAlgCat.tensorFunctor u.O).map (F.map f)).hom x) := fun x =>
    congr(CommAlgCat.Hom.hom $(((CommAlgCat.tensorFunctor u.O).mapCocone c).w f) x).symm
  have hτa : τ.comp a hw = τ.comp a' hw := rP.hom_ext rX (by
    show algHomEquivSpec (τ.toAlgHom.comp a.toAlgHom) ≫ _ =
      algHomEquivSpec (τ.toAlgHom.comp a'.toAlgHom) ≫ _
    rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, ha, ha', reassoc_of% hτ,
      reassoc_of% hτ, h])
  obtain ⟨l, v, hv⟩ := AffineTorsor.Hom.exists_stage_eq hG a a' τ
    (congrArg AffineTorsor.Hom.toAlgHom hτa)
  refine ⟨l, v, fun {Q'} m => ?_⟩
  obtain ⟨rQ'⟩ := exists_affineRestriction Q' (u.chart (F.obj l))
  obtain ⟨ν, hν⟩ := rQ.exists_hom rQ' m (u.naturality (F.map v))
  obtain ⟨e, he, -⟩ := (rQ.torsor.baseChangeHom
    ((CommAlgCat.tensorFunctor u.O).map (F.map v)).hom).existsUnique_extend
      (χ := AlgHom.id k _) (χ' := ((CommAlgCat.tensorFunctor u.O).map (F.map v)).hom)
      (fun _ => rfl) ν
  have hνa : ν.toAlgHom.comp a.toAlgHom = ν.toAlgHom.comp a'.toAlgHom := by
    rw [← he, AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact congrArg e.toAlgHom.comp hv
  have := rQ'.isIso_point
  rw [← cancel_epi rQ'.point, ← reassoc_of% hν, ← reassoc_of% hν, ← ha, ← ha',
    ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, hνa]

end AlgebraicGeometry.SchemeTorsor

end
