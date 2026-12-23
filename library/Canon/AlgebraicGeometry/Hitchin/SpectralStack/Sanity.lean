import Canon.AlgebraicGeometry.Hitchin.SpectralStack
import Canon.AlgebraicGeometry.Hitchin.Map.Sanity
import Canon.AlgebraicGeometry.Stack.BunG.Sanity
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.GmCoefficient
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.GmTorus

/-!
# Spectral data of a torus

For a torus `𝒢` the cameral cover is the curve itself, there are no roots, and a spectral datum is a
`𝒢`-bundle. So the spectral datum of a Higgs bundle is its `𝒢`-bundle.
-/

namespace ComplementaryLemmas.SpectralStackSanity

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped MonObj

section Torsor

variable {Z : Scheme.{u}} {𝒢 : Over Z} [GrpObj 𝒢] {Y Y' : Over Z}

/-- A torsor over `Y` as a torsor over an isomorphic scheme. -/
abbrev torsorOfIso (P : Scheme.Torsor 𝒢 Y) (e : Y ≅ Y') : Scheme.Torsor 𝒢 Y' where
  tot := P.tot
  proj := P.proj ≫ e.hom
  smul_proj := by rw [reassoc_of% P.smul_proj]
  isIso_act := by
    have := P.isIso_act
    have h : pullback.lift (ModObj.smul (M := 𝒢) (X := P.tot)) (snd 𝒢 P.tot)
        (show _ ≫ P.proj ≫ e.hom = _ ≫ P.proj ≫ e.hom by rw [reassoc_of% P.smul_proj]) =
        pullback.lift (ModObj.smul (M := 𝒢) (X := P.tot)) (snd 𝒢 P.tot) P.smul_proj ≫
          pullback.map P.proj P.proj (P.proj ≫ e.hom) (P.proj ≫ e.hom) (𝟙 _) (𝟙 _) e.hom
            (Category.id_comp _).symm (Category.id_comp _).symm := by
      apply pullback.hom_ext
      · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        exact (Category.comp_id _).symm
      · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        exact (Category.comp_id _).symm
    rw [h]
    infer_instance
  flat := by
    have := P.flat
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget Z).map e.hom))
    rw [Over.comp_left]
    infer_instance
  surjective := by
    have := P.surjective
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget Z).map e.hom))
    rw [Over.comp_left]
    infer_instance
  locallyOfFinitePresentation := by
    have := P.locallyOfFinitePresentation
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget Z).map e.hom))
    rw [Over.comp_left]
    infer_instance

lemma smul_comp_proj {T : Over Z} (P : Scheme.Torsor 𝒢 Y) (g : T ⟶ 𝒢) (l : T ⟶ P.tot) :
    (g • l) ≫ P.proj = l ≫ P.proj := by
  rw [Hom.smul_def, Category.assoc, P.smul_proj, lift_snd_assoc]

lemma existsUnique_smul_eq {T : Over Z} (P : Scheme.Torsor 𝒢 Y) (l l' : T ⟶ P.tot)
    (h : l' ≫ P.proj = l ≫ P.proj) : ∃! t : T ⟶ 𝒢, t • l = l' := by
  have := P.isIso_act
  let s := pullback.lift (ModObj.smul (M := 𝒢) (X := P.tot)) (snd 𝒢 P.tot) P.smul_proj
  have hs (t : T ⟶ 𝒢) : lift t l ≫ s = pullback.lift (t • l) l (smul_comp_proj P t l) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, lift_snd]
  have h₀ : (pullback.lift l' l h ≫ inv s) ≫ snd 𝒢 P.tot = l := by
    rw [Category.assoc, (IsIso.inv_comp_eq s).2 (pullback.lift_snd _ _ _).symm, pullback.lift_snd]
  refine ⟨(pullback.lift l' l h ≫ inv s) ≫ fst 𝒢 P.tot, ?_, fun t ht => ?_⟩
  · have h₁ := hs ((pullback.lift l' l h ≫ inv s) ≫ fst 𝒢 P.tot)
    have h₂ : lift ((pullback.lift l' l h ≫ inv s) ≫ fst 𝒢 P.tot) l =
        pullback.lift l' l h ≫ inv s := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
      · rw [lift_snd, h₀]
    rw [h₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h₁
    have h₃ := congrArg (· ≫ pullback.fst _ _) h₁
    simpa only [pullback.lift_fst] using h₃.symm
  · have h₁ := hs t
    subst ht
    rw [← h₁, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, lift_fst]

end Torsor

section General

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}
  {Q : A.ChevalleyQuotient} {W : Type v} [Group W] [Finite W] {D : Q.CameralPresentation W}
  {b : Over.mk (𝟙 X) ⟶ Q.quot}

/-- A commutative group has no roots, so every point of a spectral datum is framed. -/
theorem mem_framed_of_isCommMonObj [IsCommMonObj 𝒢] {Y : Over X} (d : SpectralDatum D b Y)
    {Z : Over X} (l : Z ⟶ d.torsor.tot) : l ∈ d.framed.obj (op Z) := by
  obtain ⟨Z', f, t, h₁, h₂, h₃, h⟩ := d.exists_smul_mem_framed l
  refine d.mem_framed_of_cover f l h₁ h₂ h₃ ?_
  have := (d.smul_mem_framed_iff t⁻¹ _ h).2 fun _ f g _ => mul_comm (G := _ ⟶ 𝒢) _ _
  rwa [inv_smul_smul] at this

/-- A morphism of spectral data over an isomorphism of test schemes is an isomorphism of bundles:
the stack is fibred in groupoids. -/
theorem isIso_tot {a c : SpectralStack p D b} (f : a ⟶ c) [IsIso (SpectralStack.Hom.base f)] :
    IsIso (SpectralStack.Hom.tot f) :=
  (SpectralStack.Hom.isPullback f).isIso_fst_of_isIso

/-- A Higgs bundle over a test scheme other than `S` is not the origin of an identification. -/
theorem isEmpty_identification (o : HiggsFibre p Q b) (h : ¬ IsIso o.left.toBun.base.hom) :
    IsEmpty (SpectralDataIdentification p D b o) :=
  ⟨fun I => h I.isIso_base⟩

/-- A point of the `𝒯`-bundle of a Higgs bundle is determined by its value at one point of the
origin. -/
theorem eq_of_eval_eq {o : HiggsFibre p Q b} (I : SpectralDataIdentification p D b o)
    (h : HiggsFibre p Q b) {Z : Over X} (l l' : Z ⟶ (I.equiv.functor.obj h).datum.torsor.tot)
    (hl : l' ≫ (I.equiv.functor.obj h).datum.torsor.proj =
      l ≫ (I.equiv.functor.obj h).datum.torsor.proj) (e : Z ⟶ o.left.toBun.torsor.tot) (he he')
    (H : I.eval h l' e he' = I.eval h l e he) : l' = l := by
  obtain ⟨t, rfl, -⟩ := existsUnique_smul_eq _ l l' hl
  rw [I.eval_smul h t l e he he'] at H
  obtain ⟨s, -, hs⟩ := existsUnique_smul_eq h.left.toBun.torsor (I.eval h l e he) _ rfl
  have h₁ : t ≫ D.torus.incl = 1 := (hs _ H).trans (hs 1 (one_smul _ _)).symm
  have hm : Mono D.torus.incl := by
    have := D.torus.isClosedImmersion
    exact Over.mono_of_mono_left _
  have := D.torus.isMonHom
  have h₂ : t = 1 := (cancel_mono D.torus.incl).1 (h₁.trans (by
    rw [MonObj.one_comp]))
  rw [h₂, one_smul]

end General

section Torus

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] [IsCommMonObj 𝒢]
  {A : HiggsCoefficient p 𝒢} (h𝒢 : GroupScheme.IsTorus ⟨𝒢⟩)
  (hA : ModObj.smul (M := 𝒢) (X := A.tot) = snd 𝒢 A.tot) (b : Over.mk (𝟙 X) ⟶ A.tot)

/-- The cameral cover of a section for a torus. -/
abbrev torusCover : Action (Over X) (Equiv.Perm (Fin 1)) :=
  cameralCover (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b

lemma isIso_torusCover_hom : IsIso (torusCover h𝒢 hA b).V.hom := by
  change IsIso (pullback.snd (𝟙 A.tot.left) b.left)
  infer_instance

lemma isIso_snd (Y : Over X) : IsIso (snd (torusCover h𝒢 hA b).V Y) := by
  have := isIso_torusCover_hom h𝒢 hA b
  have h : IsIso ((Over.forget X).map (snd (torusCover h𝒢 hA b).V Y)) := by
    change IsIso (snd (torusCover h𝒢 hA b).V Y).left
    rw [Over.snd_left]
    infer_instance
  exact isIso_of_reflects_iso _ (Over.forget X)

omit h𝒢 hA b in
lemma eq_of_conj {Z : Over X} (n t t' : Z ⟶ 𝒢) (h : n * (t ≫ 𝟙 𝒢) = (t' ≫ 𝟙 𝒢) * n) : t = t' := by
  rw [Category.comp_id, Category.comp_id, mul_comm t'] at h
  exact mul_left_cancel h

/-- The spectral datum of a `𝒯`-bundle. -/
def torusDatum {Y : Over X} (P : Scheme.Torsor 𝒢 Y) :
    SpectralDatum (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b Y where
  torsor :=
    have := isIso_snd h𝒢 hA b Y
    torsorOfIso P (asIso (snd (torusCover h𝒢 hA b).V Y)).symm
  act := 1
  act_proj w := by
    rw [Subsingleton.elim w 1, map_one, map_one]
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg _ (MonoidalCategory.id_whiskerRight _ _).symm))
  smul_act w _ n t t' l _ h := by
    obtain rfl : t = t' := eq_of_conj n t t' h
    exact (Category.comp_id _).trans (congrArg (t • ·) (Category.comp_id _).symm)
  framed := ⊤
  smul_mem_framed_iff t l _ := iff_of_true trivial fun _ f h _ => mul_comm _ _
  act_mem_framed _ _ _ _ := trivial
  act_eq_of_mem_framed _ _ _ _ _ := Category.comp_id _
  exists_smul_mem_framed {Z} l := ⟨Z, 𝟙 Z, 1, inferInstanceAs (Flat (𝟙 Z.left)),
    inferInstanceAs (Surjective (𝟙 Z.left)),
    inferInstanceAs (LocallyOfFinitePresentation (𝟙 Z.left)), trivial⟩
  mem_framed_of_cover _ _ _ _ _ _ := trivial

/-- The Higgs bundles of a torus with Higgs field `b`. -/
abbrev torusFibre :=
  HiggsFibre p (HitchinMapSanity.trivialChevalleyQuotient hA) b

omit [IsCommMonObj 𝒢] in
lemma comp_from {Y Z : Over X} (f : Y ⟶ Z) :
    f ≫ Over.mkIdTerminal.from Z ≫ b = Over.mkIdTerminal.from Y ≫ b :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (Over.mkIdTerminal.hom_ext _ _))

omit [IsCommMonObj 𝒢] in
variable {hA b} in
lemma sec_eq (h : torusFibre hA b) : h.left.sec = Over.mkIdTerminal.from _ ≫ b := by
  have h₁ := HitchinMapSanity.proj_hitchin (HitchinMapSanity.trivialChevalleyQuotient hA) h.left
  rw [← HitchinMapSanity.hitchinFiber_hitchin h] at h₁
  exact (Category.comp_id _).symm.trans (h₁.symm.trans ((congrArg (h.left.toBun.torsor.proj ≫ ·)
    (comp_from b _)).trans (comp_from b _)))

/-- The spectral data of the Higgs bundles of a torus. -/
def torusFunctor : torusFibre hA b ⥤
    SpectralStack p (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b where
  obj h := ⟨h.left.toBun.base, torusDatum h𝒢 hA b h.left.toBun.torsor⟩
  map {h h'} f :=
    { base := Bun.Hom.base (Subtype.val f.left)
      tot := Bun.Hom.tot (Subtype.val f.left)
      isModHom := Bun.Hom.isModHom (Subtype.val f.left)
      isPullback := by
        have := isIso_snd h𝒢 hA b ((Over.pullback p).obj h.left.toBun.base)
        have := isIso_snd h𝒢 hA b ((Over.pullback p).obj h'.left.toBun.base)
        refine (Bun.Hom.isPullback (Subtype.val f.left)).paste_vert
          (IsPullback.of_vert_isIso ⟨?_⟩)
        rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq, Category.assoc,
          IsIso.eq_inv_comp]
        exact (whiskerLeft_snd _ _).symm
      act_tot w := (Category.id_comp _).trans (Category.comp_id _).symm
      tot_mem_framed _ _ := trivial }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (torusFunctor h𝒢 hA b).Faithful where
  map_injective {_ _} _ _ h := CostructuredArrow.hom_ext _ _ (Subtype.ext (Bun.Hom.ext
    (congrArg SpectralStack.Hom.base h) (congrArg SpectralStack.Hom.tot h)))

lemma isPullback_snd {Y Y' : Over X} (f : Y ⟶ Y') : IsPullback ((torusCover h𝒢 hA b).V ◁ f)
    (snd (torusCover h𝒢 hA b).V Y) (snd (torusCover h𝒢 hA b).V Y') f :=
  have := isIso_snd h𝒢 hA b Y
  have := isIso_snd h𝒢 hA b Y'
  IsPullback.of_vert_isIso ⟨whiskerLeft_snd _ _⟩

lemma torusDatum_proj_snd {Y : Over X} (P : Scheme.Torsor 𝒢 Y) :
    (torusDatum h𝒢 hA b P).torsor.proj ≫ snd _ _ = P.proj := by
  have := isIso_snd h𝒢 hA b Y
  change (P.proj ≫ inv (snd (torusCover h𝒢 hA b).V Y)) ≫ snd (torusCover h𝒢 hA b).V Y = P.proj
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

omit [GrpObj 𝒢] [IsCommMonObj 𝒢] in
lemma isPullback_of_eq {P Y Z T : Over X} {f : P ⟶ Y} {g g' : P ⟶ Z} {h h' : Y ⟶ T} {k : Z ⟶ T}
    (H : IsPullback f g h k) (hg : g = g') (hh : h = h') : IsPullback f g' h' k :=
  hg ▸ hh ▸ H

lemma isPullback_tot {h h' : torusFibre hA b} (φ : (torusFunctor h𝒢 hA b).obj h ⟶
    (torusFunctor h𝒢 hA b).obj h') : IsPullback φ.tot h.left.toBun.torsor.proj
      h'.left.toBun.torsor.proj ((Over.pullback p).map φ.base) :=
  isPullback_of_eq (φ.isPullback.paste_vert (isPullback_snd h𝒢 hA b ((Over.pullback p).map φ.base)))
    (torusDatum_proj_snd h𝒢 hA b _) (torusDatum_proj_snd h𝒢 hA b _)

instance : (torusFunctor h𝒢 hA b).Full where
  map_surjective {h h'} φ := by
    refine ⟨CostructuredArrow.homMk ⟨
      { base := φ.base
        tot := φ.tot
        isModHom := φ.isModHom
        isPullback := isPullback_tot h𝒢 hA b φ }, ?_⟩ ?_, rfl⟩
    · change φ.tot ≫ h'.left.sec = h.left.sec
      rw [sec_eq, sec_eq]
      exact comp_from b _
    · refine Quiver.Hom.unop_inj (Subtype.ext (Quiver.Hom.unop_inj ?_))
      exact Over.mkIdTerminal.hom_ext _ _

section Higgs

omit [IsCommMonObj 𝒢]

/-- A `𝒢`-bundle with the Higgs field `b`. -/
def constHiggs (a : Bun p 𝒢) : HiggsStack p A where
  toBun := a
  sec := Over.mkIdTerminal.from _ ≫ b
  isModHom := ⟨by
    rw [hA]
    exact (comp_from b _).trans ((whiskerLeft_snd 𝒢 _).trans (comp_from b _)).symm⟩

lemma hitchin_constHiggs (a : Bun p 𝒢) :
    (constHiggs hA b a).hitchin (HitchinMapSanity.trivialChevalleyQuotient hA) =
      Over.mkIdTerminal.from _ ≫ b := by
  have := (constHiggs hA b a).toBun.torsor.surjective
  have := (constHiggs hA b a).toBun.torsor.flat
  have := (constHiggs hA b a).toBun.torsor.locallyOfFinitePresentation
  apply Over.OverMorphism.ext
  rw [← cancel_epi (constHiggs hA b a).toBun.torsor.proj.left]
  exact congrArg CommaMorphism.left ((HitchinMapSanity.proj_hitchin
    (HitchinMapSanity.trivialChevalleyQuotient hA) (constHiggs hA b a)).trans
      ((Category.comp_id _).trans (comp_from b _).symm))

/-- A `𝒢`-bundle with the Higgs field `b`, as a point of the Hitchin fibre. -/
def fibrePoint (a : Bun p 𝒢) : torusFibre hA b :=
  CostructuredArrow.mk (Y := constHiggs hA b a)
    (Quiver.Hom.op (CategoryOfElements.homMk _ _ (Over.mkIdTerminal.from _).op
      ((comp_from b _).trans (hitchin_constHiggs hA b a).symm)))

end Higgs

variable {b} in
/-- The `𝒢`-bundle of a spectral datum. -/
def torusBun (a : SpectralStack p (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b) :
    Bun p 𝒢 :=
  have := isIso_snd h𝒢 hA b ((Over.pullback p).obj a.base)
  ⟨a.base, torsorOfIso a.datum.torsor (asIso (snd _ _))⟩

variable {b} in
lemma torusDatum_torusBun
    (a : SpectralStack p (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b) :
    (torusDatum h𝒢 hA b (torusBun h𝒢 hA a).torsor).torsor.proj = a.datum.torsor.proj := by
  have := isIso_snd h𝒢 hA b ((Over.pullback p).obj a.base)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (asIso (snd (torusCover h𝒢 hA b).V _)).hom_inv_id).trans (Category.comp_id _))

variable {b} in
lemma act_eq_id {Y : Over X}
    (d : SpectralDatum (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b Y) (w) :
    d.act w = 𝟙 d.torsor.tot := by
  rw [Subsingleton.elim w 1, map_one]
  rfl

omit [GrpObj 𝒢] [IsCommMonObj 𝒢] in
lemma isPullback_id {T V : Over X} {Y : Over S} {g g' : T ⟶ V ⊗ (Over.pullback p).obj Y}
    (h : g = g') : IsPullback (𝟙 T) g g' (V ◁ (Over.pullback p).map (𝟙 Y)) := by
  rw [h, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
  exact IsPullback.id_horiz _

instance : (torusFunctor h𝒢 hA b).EssSurj where
  mem_essImage a := by
    have : IsModHom (HitchinMapSanity.torusCameralPresentation h𝒢 hA).torus.X
      (𝟙 a.datum.torsor.tot) := inferInstance
    refine ⟨fibrePoint hA b (torusBun h𝒢 hA a), ⟨
      { hom := SpectralStack.Hom.mk (𝟙 a.base) (𝟙 a.datum.torsor.tot) (isModHom := this)
          (isPullback_id (torusDatum_torusBun h𝒢 hA a)) (fun w => ?_) fun _ _ =>
            mem_framed_of_isCommMonObj _ _
        inv := SpectralStack.Hom.mk (𝟙 a.base) (𝟙 a.datum.torsor.tot) (isModHom := this)
          (isPullback_id (torusDatum_torusBun h𝒢 hA a).symm) (fun w => ?_) fun _ _ => trivial
        hom_inv_id := SpectralStack.Hom.ext (Category.id_comp _) (Category.id_comp _)
        inv_hom_id := SpectralStack.Hom.ext (Category.id_comp _) (Category.id_comp _) }⟩⟩
    all_goals
      rw [act_eq_id, act_eq_id]
      rfl

instance : (torusFunctor h𝒢 hA b).IsEquivalence where

variable [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom]

/-- The trivial bundle with the Higgs field `b`. -/
abbrev trivialPoint : torusFibre hA b :=
  fibrePoint hA b ⟨Over.mk (𝟙 S), BunGSanity.trivialTorsor 𝒢 _⟩

omit [IsCommMonObj 𝒢] [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom] in
lemma lift_mul_fst {Y Z : Over X} (g : Z ⟶ 𝒢) (l : Z ⟶ 𝒢 ⊗ Y) :
    lift g l ≫ ((α_ 𝒢 𝒢 Y).inv ≫ μ[𝒢] ▷ Y) ≫ fst 𝒢 Y = g * (l ≫ fst 𝒢 Y) := by
  rw [Hom.mul_def, Category.assoc, whiskerRight_fst, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp

omit [IsCommMonObj 𝒢] in
lemma smul_fst {Y Z : Over X} (g : Z ⟶ 𝒢) (l : Z ⟶ (BunGSanity.trivialTorsor 𝒢 Y).tot) :
    (g • l) ≫ fst 𝒢 Y = g * (l ≫ fst 𝒢 Y) :=
  (Category.assoc _ _ _).trans (lift_mul_fst g l)

/-- The identification for a torus. -/
def torusIdentification : SpectralDataIdentification p
    (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b (trivialPoint hA b) where
  isIso_base := inferInstanceAs (IsIso (𝟙 S))
  equiv := (torusFunctor h𝒢 hA b).asEquivalence
  overBase := Iso.refl _
  eval h Z l e _ := (show Z ⟶ 𝒢 from e ≫ fst 𝒢 _) • (show Z ⟶ h.left.toBun.torsor.tot from l)
  eval_proj h Z l e he := by
    refine (smul_comp_proj _ _ _).trans (congrArg (l ≫ ·)
      ((torusDatum_proj_snd h𝒢 hA b _).symm.trans (congrArg (_ ≫ ·) ?_)))
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  eval_sec h Z l e he := by
    rw [sec_eq, sec_eq]
    exact (comp_from b _).trans (comp_from b _).symm
  comp_eval h Z Z' f l e he he' :=
    (congrArg (· • (show Z' ⟶ h.left.toBun.torsor.tot from f ≫ l)) (Category.assoc f e _)).trans
      (ModObj.comp_smul f _ _).symm
  eval_smul h Z t l e he he' := by
    let l' : Z ⟶ h.left.toBun.torsor.tot := l
    let t' : Z ⟶ 𝒢 := t
    change (e ≫ fst 𝒢 _) • t' • l' = (t' ≫ 𝟙 𝒢) • (e ≫ fst 𝒢 _) • l'
    rw [Category.comp_id, smul_smul, smul_smul, mul_comm]
  eval_act h w Z g l e he he' := by
    let l' : Z ⟶ h.left.toBun.torsor.tot := l
    change ((g • e) ≫ fst 𝒢 _) • (l' ≫ 𝟙 _) = g • (e ≫ fst 𝒢 _) • l'
    rw [Category.comp_id, smul_smul]
    exact congrArg (· • l') (smul_fst g e)
  eval_map {h h'} f Z l e he he' := by
    let l' : Z ⟶ h.left.toBun.torsor.tot := l
    have := Bun.Hom.isModHom (Subtype.val f.left)
    exact (IsModHom.map_smul (Bun.Hom.tot (Subtype.val f.left)) (e ≫ fst 𝒢 _) l').symm
  exists_section := by
    have := isIso_snd h𝒢 hA b ((Over.pullback p).obj (Over.mk (𝟙 S)))
    let i := asIso (snd (torusCover h𝒢 hA b).V ((Over.pullback p).obj (Over.mk (𝟙 S))))
    refine ⟨lift 1 (snd _ _), ?_, trivial, fun w => ?_, fun {Z} x e he => ?_⟩
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ i.inv) (lift_snd _ _)).trans i.hom_inv_id)
    · rw [Subsingleton.elim w 1, map_one, map_one]
      exact (Category.comp_id _).trans ((congrArg (· ≫ _)
        (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)).symm
    · apply CartesianMonoidalCategory.hom_ext
      · refine (smul_fst (Y := (Over.pullback p).obj (Over.mk (𝟙 S))) _ _).trans ?_
        have h : (x ≫ lift 1 (snd _ _)) ≫ fst 𝒢 ((Over.pullback p).obj (Over.mk (𝟙 S))) = 1 :=
          (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (lift_fst _ _)).trans
            (MonObj.comp_one _))
        exact (congrArg ((e ≫ fst 𝒢 _) * ·) h).trans (mul_one _)
      · exact (IsTerminal.isTerminalObj (Over.pullback p) _ Over.mkIdTerminal).hom_ext _ _

omit [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom] in
lemma field_eq : cameralCover.field (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b =
    Over.mkIdTerminal.from (torusCover h𝒢 hA b).V ≫ b := by
  have h : (Over.mkIdTerminal.from (torusCover h𝒢 hA b).V).left = (torusCover h𝒢 hA b).V.hom :=
    (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from (torusCover h𝒢 hA b).V))
  exact Over.OverMorphism.ext ((pullback.condition (f := 𝟙 A.tot.left) (g := b.left)).trans
    (congrArg (· ≫ b.left) h.symm))

/-- The unit of the trivial bundle. -/
abbrev unitPoint (Z : Over X) : Z ⟶ (trivialPoint hA b).left.toBun.torsor.tot :=
  lift 1 ((IsTerminal.isTerminalObj (Over.pullback p) _ Over.mkIdTerminal).from Z)

lemma comp_unitPoint {Z Z' : Over X} (f : Z' ⟶ Z) :
    f ≫ unitPoint hA b Z = unitPoint hA b Z' := by
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (lift_fst _ _)).trans ?_)
    exact (MonObj.comp_one f).trans (lift_fst _ _).symm
  · exact (IsTerminal.isTerminalObj (Over.pullback p) _ Over.mkIdTerminal).hom_ext _ _

lemma unitPoint_sec {Z : Over X} {Y : Over X} (l : Z ⟶ (torusCover h𝒢 hA b).V ⊗ Y) :
    unitPoint hA b Z ≫ (trivialPoint hA b).left.sec = l ≫ fst _ _ ≫ cameralCover.field
      (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b := by
  rw [field_eq]
  exact (comp_from b _).trans (((congrArg (l ≫ ·) (comp_from b _)).trans (comp_from b _))).symm

/-- For a torus, every identification sends a Higgs bundle to its `𝒢`-bundle. -/
theorem exists_isModHom (I : SpectralDataIdentification p
    (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b (trivialPoint hA b))
    (h : torusFibre hA b) :
    ∃ φ : (I.equiv.functor.obj h).datum.torsor.tot ⟶ h.left.toBun.torsor.tot,
      (∀ {Z : Over X} (t : Z ⟶ (HitchinMapSanity.torusCameralPresentation h𝒢 hA).torus.X)
        (l : Z ⟶ (I.equiv.functor.obj h).datum.torsor.tot), (t • l) ≫ φ =
          (t ≫ (HitchinMapSanity.torusCameralPresentation h𝒢 hA).torus.incl) • (l ≫ φ)) ∧
      φ ≫ h.left.toBun.torsor.proj = (I.equiv.functor.obj h).datum.torsor.proj ≫ snd _ _ ≫
        (Over.pullback p).map (I.overBase.hom.app h) := by
  have H {Z : Over X} (l : Z ⟶ (I.equiv.functor.obj h).datum.torsor.tot) :
      unitPoint hA b Z ≫ (trivialPoint hA b).left.sec =
        l ≫ (I.equiv.functor.obj h).datum.torsor.proj ≫ fst _ _ ≫ cameralCover.field
          (HitchinMapSanity.torusCameralPresentation h𝒢 hA) b :=
    (unitPoint_sec h𝒢 hA b (l ≫ (I.equiv.functor.obj h).datum.torsor.proj)).trans
      (Category.assoc _ _ _)
  have K {Z : Over X} (l : Z ⟶ (I.equiv.functor.obj h).datum.torsor.tot) :
      l ≫ I.eval h (𝟙 _) (unitPoint hA b _) (H _) = I.eval h l (unitPoint hA b _) (H _) := by
    rw [← I.comp_eval h l _ _ _ (by rw [comp_unitPoint]; exact H _)]
    simp only [Category.comp_id, comp_unitPoint]
  refine ⟨I.eval h (𝟙 _) (unitPoint hA b _) (H _), fun {Z} t l => ?_, ?_⟩
  · rw [K, K, I.eval_smul]
  · rw [I.eval_proj, Category.id_comp]

end Torus

section Multiplicative

open HiggsForms

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {x : Γ(X, ⊤)}

/-- The quotient of the line bundle `𝒪 · dx` by the trivial action of `𝔾_m`. -/
abbrev lineQuotient (hx : IsCoordinate p x) : (gmCoefficient hx).ChevalleyQuotient :=
  HitchinMapSanity.trivialChevalleyQuotient rfl

/-- On a scheme with a coordinate `x`, the Higgs bundles of `𝔾_m` with a given Higgs field `f dx`
are the spectral data on the cameral cover of `f`. -/
theorem exists_identification_multiplicative (hx : IsCoordinate p x)
    (b : Over.mk (𝟙 X) ⟶ affineLineOver X) :
    ∃ (D : (lineQuotient hx).CameralPresentation (Equiv.Perm (Fin 1)))
      (o : HiggsFibre p (lineQuotient hx) b), Nonempty (SpectralDataIdentification p D b o) :=
  ⟨_, _, ⟨torusIdentification (A := gmCoefficient hx) (isTorus_gmOver p) rfl b⟩⟩

end Multiplicative

end

end ComplementaryLemmas.SpectralStackSanity
