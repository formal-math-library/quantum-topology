/-
Isomorphisms of torsors over an algebra come from subalgebras of finite type.
-/
import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.AlgebraicGeometry.SubalgebraBaseChange
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PointSheaf
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Isomorphisms of torsors descend to subalgebras of finite type

Let `W` be quasi-compact and quasi-separated over `k` and `G` affine.  Two torsors on `W × S₀`
for a finitely generated subalgebra `S₀` of `A` that become isomorphic on `W × A` become
isomorphic on `W × T` for some finitely generated `T ⊇ S₀`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_subalgebra_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite ReducedPoints

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsAffineHom G.hom] {W : Over (Spec (CommRingCat.of k))} [CompactSpace W.left]
  [QuasiSeparatedSpace W.left] {A : CommAlgCat.{u} k}

/-- The spectrum of a subalgebra of finite type. -/
private abbrev specOf (S : FGSubalgebra A) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S.1))

/-- The map to the spectrum of a subalgebra from that of the algebra. -/
private abbrev toSub (S : FGSubalgebra A) :
    (algSpec (CommRingCat.of k)).obj (op A) ⟶ specOf S :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S.1.val).op

/-- The map of spectra of an inclusion of subalgebras. -/
private abbrev betweenSubs {S T : FGSubalgebra A} (h : S ≤ T) : specOf T ⟶ specOf S :=
  (algSpec (CommRingCat.of k)).map ((diagram A).map (homOfLE h)).op

omit [IsAffineHom G.hom] [CompactSpace W.left] [QuasiSeparatedSpace W.left] [GrpObj G] in
private theorem toSub_comp {S T : FGSubalgebra A} (h : S ≤ T) :
    toSub T ≫ betweenSubs h = toSub S :=
  ((algSpec (CommRingCat.of k)).map_comp _ _).symm

omit [CompactSpace W.left] [QuasiSeparatedSpace W.left] [IsAffineHom G.hom] in
/-- The total space of an inverse image is a base change to the algebra. -/
private theorem isPullback_tot {S : FGSubalgebra A} {T : Over (Spec (CommRingCat.of k))}
    (s : T ⟶ specOf S) {Q : SchemeTorsor G (W ⊗ T)} {P : SchemeTorsor G (W ⊗ specOf S)}
    (e : MapOver (W ◁ s) Q P) :
    IsPullback e.hom.left (Q.proj ≫ snd W T).left (P.proj ≫ snd W (specOf S)).left s.left :=
  (e.isPullback.paste_vert (BeilinsonDrinfeld.isPullback_whiskerLeft_snd W s)).map (Over.forget _)

set_option backward.isDefEq.respectTransparency.types false in
/-- Torsors over a quasi-compact, quasi-separated base are so. -/
private theorem compact_tot {S : FGSubalgebra A} (P : SchemeTorsor G (W ⊗ specOf S)) :
    CompactSpace P.tot.left ∧ QuasiSeparatedSpace P.tot.left ∧
      CompactSpace (P.tot ⊗ G).left ∧ QuasiSeparatedSpace (P.tot ⊗ G).left := by
  have h₀ : IsAffineHom (fst W (specOf S)).left :=
    MorphismProperty.pullback_fst (P := (@IsAffineHom : MorphismProperty Scheme.{u})) _ _
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  have : CompactSpace (W ⊗ specOf S).left :=
    QuasiCompact.compactSpace_of_compactSpace (fst W (specOf S)).left
  have : QuasiSeparatedSpace (W ⊗ specOf S).left :=
    quasiSeparatedSpace_of_quasiSeparated (fst W (specOf S)).left
  have h₁ : IsAffineHom P.proj.left := P.isAffineHom_proj
  have : CompactSpace P.tot.left := QuasiCompact.compactSpace_of_compactSpace P.proj.left
  have : QuasiSeparatedSpace P.tot.left := quasiSeparatedSpace_of_quasiSeparated P.proj.left
  have h₂ : IsAffineHom (fst P.tot G).left :=
    MorphismProperty.pullback_fst (P := (@IsAffineHom : MorphismProperty Scheme.{u})) _ _
      ‹IsAffineHom G.hom›
  exact ⟨inferInstance, inferInstance,
    QuasiCompact.compactSpace_of_compactSpace (fst P.tot G).left,
    quasiSeparatedSpace_of_quasiSeparated (fst P.tot G).left⟩

omit [IsAffineHom G.hom] in
/-- A map of torsors over a map of their bases is equivariant. -/
private theorem act_hom_comp {B B' T : Over (Spec (CommRingCat.of k))} {f : B' ⟶ B}
    {P' : SchemeTorsor G B'} {P : SchemeTorsor G B} (r : MapOver f P' P) (b : P.tot ⟶ T) :
    lift (fst _ G ≫ r.hom) (snd _ G) ≫ P.act ≫ b = P'.act ≫ r.hom ≫ b := by
  rw [← reassoc_of% r.act_hom]

/-- **Isomorphisms of torsors descend**: torsors on `W × S₀` that are isomorphic on `W × A` are
isomorphic on `W × T` for some subalgebra `T ⊇ S₀` of finite type. -/
theorem exists_subalgebra_iso {S₀ : FGSubalgebra A}
    (P Q : SchemeTorsor G (W ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S₀.1))))
    (e : P.pullback (W ◁ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S₀.1.val).op) ⟶
      Q.pullback (W ◁ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S₀.1.val).op)) :
    ∃ (T : FGSubalgebra A) (hT : S₀ ≤ T), Nonempty
      (P.pullback (W ◁ (algSpec (CommRingCat.of k)).map ((diagram A).map (homOfLE hT)).op) ≅
        Q.pullback (W ◁ (algSpec (CommRingCat.of k)).map ((diagram A).map (homOfLE hT)).op)) := by
  let PA := P.pullback (W ◁ toSub S₀)
  let a : PA.tot ⟶ Q.tot := e.hom ≫ Q.pullbackFst (W ◁ toSub S₀)
  have ha : a ≫ Q.proj = P.pullbackFst (W ◁ toSub S₀) ≫ P.proj := by
    rw [Category.assoc, pullbackFst_proj, pullbackFst_proj, e.hom_proj_assoc]
  obtain ⟨_, _, -, -⟩ := compact_tot P
  have : LocallyOfFinitePresentation Q.proj.left := Q.locallyOfFinitePresentation
  obtain ⟨T, hT, hb⟩ := Scheme.exists_subalgebra_hom (f := Q.proj.left) (g := P.proj.left)
    (π := (P.proj ≫ snd W (specOf S₀)).left)
    (isPullback_tot (toSub S₀) (MapOver.ofPullback P _)) a.left (congrArg (·.left) ha)
  let PT := P.pullback (W ◁ betweenSubs hT)
  obtain ⟨b, hbQ, hba⟩ := hb (isPullback_tot (betweenSubs hT) (MapOver.ofPullback P _))
  let bT : PT.tot ⟶ Q.tot := Over.homMk b (by
    rw [← Over.w Q.proj, ← Category.assoc, hbQ, Category.assoc, Over.w P.proj]
    exact Over.w (P.pullbackFst (W ◁ betweenSubs hT)))
  have hbT : bT ≫ Q.proj = PT.proj ≫ (W ◁ betweenSubs hT) := by
    rw [← pullbackFst_proj]
    exact Over.OverMorphism.ext hbQ
  let r : MapOver (W ◁ toSub T) PA PT :=
    (MapOver.ofPullback P (W ◁ betweenSubs hT)).lift (MapOver.ofPullback P (W ◁ toSub S₀))
      (W ◁ toSub T) (by rw [← MonoidalCategory.whiskerLeft_comp, toSub_comp])
  have hr : r.hom ≫ bT = a := by
    refine Over.OverMorphism.ext (hba r.hom.left
      (congrArg (fun m : PA.tot ⟶ P.tot ↦ m.left) (MapOver.lift_hom_fst
        (MapOver.ofPullback P (W ◁ betweenSubs hT)) (MapOver.ofPullback P (W ◁ toSub S₀)) _ _))
      ?_)
    have : r.hom ≫ PT.proj ≫ snd W (specOf T) = (PA.proj ≫ snd W _) ≫ toSub T := by
      rw [← Category.assoc, r.isPullback.w, Category.assoc, Category.assoc, whiskerLeft_snd]
    exact congrArg (·.left) this
  -- equivariance, over a larger subalgebra
  let a₁ : PT.tot ⊗ G ⟶ Q.tot := PT.act ≫ bT
  let a₂ : PT.tot ⊗ G ⟶ Q.tot := lift (fst _ _ ≫ bT) (snd _ _) ≫ Q.act
  let rG : PA.tot ⊗ G ⟶ PT.tot ⊗ G := lift (fst _ _ ≫ r.hom) (snd _ _)
  have hagree : rG ≫ a₁ = rG ≫ a₂ := by
    refine (act_hom_comp r bT).trans ?_
    rw [hr, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hr]
    change PA.act ≫ e.hom ≫ Q.pullbackFst _ = _
    rw [reassoc_of% e.act_hom, act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]
  obtain ⟨-, -, _, _⟩ := compact_tot PT
  have : LocallyOfFiniteType Q.proj.left := inferInstance
  have hG₁ : (a₁ ≫ Q.proj).left = (fst _ G ≫ PT.proj ≫ (W ◁ betweenSubs hT)).left := by
    rw [Category.assoc, hbT, reassoc_of% PT.act_proj]
  have hG₂ : (a₂ ≫ Q.proj).left = (fst _ G ≫ PT.proj ≫ (W ◁ betweenSubs hT)).left := by
    rw [Category.assoc, Q.act_proj, lift_fst_assoc, Category.assoc, hbT]
  obtain ⟨T', hT', hT'eq⟩ := Scheme.exists_subalgebra_hom_eq (f := Q.proj.left)
    (g := (fst _ G ≫ PT.proj ≫ (W ◁ betweenSubs hT)).left)
    (π := (fst _ G ≫ PT.proj ≫ snd W (specOf T)).left)
    (((isPullback_map_fst r.hom G).map (Over.forget _)).paste_vert
      (isPullback_tot (toSub T) r)) a₁.left a₂.left hG₁ hG₂ (congrArg (·.left) hagree)
  let PT' := P.pullback (W ◁ betweenSubs (hT.trans hT'))
  let r' : MapOver (W ◁ betweenSubs hT') PT' PT :=
    (MapOver.ofPullback P (W ◁ betweenSubs hT)).lift (MapOver.ofPullback P _)
      (W ◁ betweenSubs hT') (by
        rw [← MonoidalCategory.whiskerLeft_comp]
        exact congrArg (W ◁ ·) ((algSpec (CommRingCat.of k)).map_comp _ _).symm)
  have hr' : r'.hom ≫ PT.proj ≫ (W ◁ betweenSubs hT) =
      PT'.proj ≫ (W ◁ betweenSubs (hT.trans hT')) := by
    rw [← Category.assoc, r'.isPullback.w, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (PT'.proj ≫ W ◁ ·) ((algSpec (CommRingCat.of k)).map_comp _ _).symm
  let φ : PT' ⟶ Q.pullback (W ◁ betweenSubs (hT.trans hT')) :=
    { hom := (Q.isPullback_pullbackFst _).lift (r'.hom ≫ bT) PT'.proj
        (by rw [Category.assoc, hbT, hr'])
      hom_proj := IsPullback.lift_snd _ _ _ _
      act_hom := by
        apply (Q.isPullback_pullbackFst _).hom_ext
        · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, act_pullbackFst,
            comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, IsPullback.lift_fst,
            reassoc_of% r'.act_hom]
          refine (show lift (fst _ _ ≫ r'.hom) (snd _ _) ≫ a₁ =
            lift (fst _ _ ≫ r'.hom) (snd _ _) ≫ a₂ from Over.OverMorphism.ext (hT'eq
              (((isPullback_map_fst r'.hom G).map (Over.forget _)).paste_vert
                (isPullback_tot (betweenSubs hT') r')))).trans ?_
          change lift _ _ ≫ lift _ _ ≫ Q.act = _
          rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
        · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, (Q.pullback _).act_proj,
            lift_fst_assoc, Category.assoc, IsPullback.lift_snd, PT'.act_proj] }
  exact ⟨T', hT.trans hT', ⟨isoMk (@asIso _ _ _ _ φ.hom (isIso_hom φ)) φ.hom_proj φ.act_hom⟩⟩

end AlgebraicGeometry.SchemeTorsor
