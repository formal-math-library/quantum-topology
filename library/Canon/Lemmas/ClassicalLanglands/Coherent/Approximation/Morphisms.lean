/-
Morphisms between base changes to a cofiltered limit come from a finite stage.
-/
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Descending morphisms of base changes along an affine limit

Let `c` be the limit of a cofiltered diagram `D` of schemes with affine transition maps, let `P`
be quasi-compact and quasi-separated over `D i` and let `P'` be its base change to `c.pt`.
A morphism out of `P'` into a scheme locally of finite presentation comes from the base change of
`P` to some stage, two such morphisms that agree on `P'` agree at some stage, and a morphism that
becomes an isomorphism over `c.pt` is one at some stage.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace GLCoherent

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)

set_option backward.isDefEq.respectTransparency false in
/-- The base changes of `p : P ⟶ D i` to the stages over `i`. -/
@[simps]
noncomputable def baseDiagram {i : I} {P : Scheme.{u}} (p : P ⟶ D.obj i) : Over i ⥤ Scheme.{u} where
  obj j := pullback (D.map j.hom) p
  map {j k} f := pullback.lift (pullback.fst _ _ ≫ D.map f.left) (pullback.snd _ _)
    (by rw [Category.assoc, ← D.map_comp, Over.w f, pullback.condition])
  map_id j := by apply pullback.hom_ext <;> simp
  map_comp f g := by apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- The base change of `p` to the limit, as a cone on its base changes to the stages. -/
@[simps]
noncomputable def baseCone {i : I} {P : Scheme.{u}} (p : P ⟶ D.obj i) :
    Cone (baseDiagram D p) where
  pt := pullback (c.π.app i) p
  π := { app := fun j => pullback.lift (pullback.fst _ _ ≫ c.π.app j.left) (pullback.snd _ _)
          (by rw [Category.assoc, c.w, pullback.condition])
         naturality := fun j k f => by apply pullback.hom_ext <;> simp }

variable [IsCofiltered I]

attribute [local instance] IsCofiltered.isConnected

set_option backward.isDefEq.respectTransparency false in
/-- Base change commutes with cofiltered limits. -/
noncomputable def isLimitBaseCone {i : I} {P : Scheme.{u}} (p : P ⟶ D.obj i) (hc : IsLimit c) :
    IsLimit (baseCone D c p) :=
  (IsLimit.ofIsoLimit (isLimitOfPreserves (Over.pullback p ⋙ Over.forget _)
    (Over.isLimitConePost i hc)) (Cone.ext (Iso.refl _) (fun _ => (Category.id_comp _).symm)) :)

variable [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

set_option backward.isDefEq.respectTransparency false in
instance {i : I} {P : Scheme.{u}} (p : P ⟶ D.obj i) {j k : Over i} (f : j ⟶ k) :
    IsAffineHom ((baseDiagram D p).map f) := by
  have h (l : Over i) : IsAffineHom (pullback.snd (D.map l.hom) p) :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ inferInstance
  have : IsAffineHom ((baseDiagram D p).map f ≫ pullback.snd (D.map k.hom) p) := by
    simp only [baseDiagram_map, pullback.lift_snd]
    exact h j
  have := h k
  exact .of_comp _ (pullback.snd (D.map k.hom) p)

set_option backward.isDefEq.respectTransparency false in
instance {i : I} {P : Scheme.{u}} (p : P ⟶ D.obj i) [CompactSpace P] (j : Over i) :
    CompactSpace ((baseDiagram D p).obj j) :=
  have : IsAffineHom (pullback.snd (D.map j.hom) p) :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ inferInstance
  QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map j.hom) p)

set_option backward.isDefEq.respectTransparency false in
instance {i : I} {P : Scheme.{u}} (p : P ⟶ D.obj i) [QuasiSeparatedSpace P] (j : Over i) :
    QuasiSeparatedSpace ((baseDiagram D p).obj j) :=
  have : IsAffineHom (pullback.snd (D.map j.hom) p) :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ inferInstance
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map j.hom) p)

variable {i : I} {P Q S : Scheme.{u}} (p : P ⟶ D.obj i) {P' : Scheme.{u}} {pP : P' ⟶ c.pt}
  {ψ : P' ⟶ P} (sq : IsPullback pP ψ (c.π.app i) p)

include hc sq

set_option backward.isDefEq.respectTransparency false in
/-- A morphism out of the base change to the limit into a scheme locally of finite presentation
comes from a stage. -/
theorem exists_stage_hom [CompactSpace P] [QuasiSeparatedSpace P] (q : Q ⟶ S)
    [LocallyOfFinitePresentation q] (w : P ⟶ S) (a : P' ⟶ Q) (ha : a ≫ q = ψ ≫ w) :
    ∃ (j : I) (h : j ⟶ i) (g : pullback (D.map h) p ⟶ Q),
      g ≫ q = pullback.snd _ _ ≫ w ∧
      pullback.lift (pP ≫ c.π.app j) ψ (by rw [Category.assoc, c.w, sq.w]) ≫ g = a := by
  let t : baseDiagram D p ⟶ (Functor.const _).obj S :=
    { app := fun j => pullback.snd (D.map j.hom) p ≫ w
      naturality := fun j k f => by
        simp }
  obtain ⟨j, g, hg, hgq⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (baseDiagram D p) t q (baseCone D c p) (isLimitBaseCone D c p hc)
    (sq.isoPullback.inv ≫ a) (by
      ext j
      simp [t, ha])
  refine ⟨j.left, j.hom, g, hgq, ?_⟩
  have := congr(sq.isoPullback.hom ≫ $hg)
  rw [Iso.hom_inv_id_assoc, ← Category.assoc] at this
  refine Eq.trans ?_ this
  congr 1
  apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms into a scheme locally of finite type that agree on the base change to the limit
agree on the base change to some stage. -/
theorem exists_stage_hom_eq [CompactSpace P] (q : Q ⟶ S) [LocallyOfFiniteType q] (a b : P ⟶ Q)
    (hab : a ≫ q = b ≫ q) (h : ψ ≫ a = ψ ≫ b) :
    ∃ (j : I) (e : j ⟶ i), ∀ {R : Scheme.{u}} (u : R ⟶ D.obj j) (v : R ⟶ P),
      u ≫ D.map e = v ≫ p → v ≫ a = v ≫ b := by
  let t : baseDiagram D p ⟶ (Functor.const _).obj S :=
    { app := fun j => pullback.snd (D.map j.hom) p ≫ a ≫ q
      naturality := fun j k f => by
        simp }
  obtain ⟨k, f, hk⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (baseDiagram D p) t q (baseCone D c p) (isLimitBaseCone D c p hc) (i := Over.mk (𝟙 i))
    (pullback.snd (D.map (𝟙 i)) p ≫ a) (pullback.snd (D.map (𝟙 i)) p ≫ b)
    (by simp [t]) (by simp [t, hab]) (by
      have : pullback.snd (c.π.app i) p ≫ a = pullback.snd (c.π.app i) p ≫ b := by
        rw [← sq.isoPullback_inv_snd_assoc, ← sq.isoPullback_inv_snd_assoc, h]
      simpa using this)
  refine ⟨k.left, k.hom, fun {R} u v huv => ?_⟩
  have := congr(pullback.lift u v huv ≫ $hk)
  simpa using this

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of schemes of finite presentation over a stage that becomes an isomorphism over
the limit is an isomorphism over some stage. -/
theorem exists_stage_isIso [CompactSpace P] [QuasiSeparatedSpace P]
    [LocallyOfFinitePresentation p] (q : Q ⟶ D.obj i) [CompactSpace Q] [QuasiSeparatedSpace Q]
    [LocallyOfFinitePresentation q] (g : P ⟶ Q) (hg : g ≫ q = p)
    (sq' : IsPullback pP (ψ ≫ g) (c.π.app i) q) :
    ∃ (j : I) (h : j ⟶ i), IsIso (pullback.map (D.map h) p (D.map h) q (𝟙 _) g (𝟙 _)
      (by simp) (by simp [hg])) := by
  obtain ⟨j, h, k, hk, hk'⟩ := exists_stage_hom D c hc q sq' p q ψ (by simp [hg])
  obtain ⟨m, e, hm⟩ := exists_stage_hom_eq D c hc (pullback.fst (D.map h) q)
    (P' := P') (pP := pP)
    (ψ := pullback.lift (pP ≫ c.π.app j) (ψ ≫ g) (by rw [Category.assoc, c.w, sq'.w]))
    (IsPullback.of_bot (by simpa using sq') (by simp) (IsPullback.of_hasPullback _ _)) q
    (k ≫ g) (pullback.snd _ _) (by simp [hg, hk]) (by simp [reassoc_of% hk'])
  obtain ⟨n, e', hn⟩ := exists_stage_hom_eq D c hc (pullback.fst (D.map h) p)
    (P' := P') (pP := pP)
    (ψ := pullback.lift (pP ≫ c.π.app j) ψ (by rw [Category.assoc, c.w, sq.w]))
    (IsPullback.of_bot (by simpa using sq) (by simp) (IsPullback.of_hasPullback _ _)) p
    (pullback.map (D.map h) p (D.map h) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]) ≫ k)
    (pullback.snd _ _) (by simp [hk, hg]) (by
      rw [pullback.lift_snd, ← Category.assoc]
      refine Eq.trans ?_ hk'
      congr 1
      apply pullback.hom_ext <;> simp)
  obtain ⟨l, em, en, hl⟩ := IsCofiltered.cospan e e'
  refine ⟨l, em ≫ e ≫ h, ?_⟩
  let toStage := pullback.lift (pullback.fst (D.map (em ≫ e ≫ h)) q ≫ D.map (em ≫ e))
    (pullback.snd _ _) (by simp [← pullback.condition]) (f := D.map h) (g := q)
  refine ⟨pullback.lift (pullback.fst _ _) (toStage ≫ k) (by
    simp [toStage, hk, ← pullback.condition]), ?_, ?_⟩
  · apply pullback.hom_ext
    · simp
    · have key := hn (pullback.fst (D.map (em ≫ e ≫ h)) p ≫ D.map en)
        (pullback.lift (pullback.fst _ _ ≫ D.map (em ≫ e)) (pullback.snd _ _)
          (by simp [← pullback.condition]))
        (by simp [← Functor.map_comp, hl])
      rw [pullback.lift_snd] at key
      rw [Category.assoc, pullback.lift_snd]
      simp only [Category.id_comp]
      rw [← key]
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [toStage]
  · apply pullback.hom_ext
    · simp
    · have key := hm (pullback.fst (D.map (em ≫ e ≫ h)) q ≫ D.map em) toStage
        (by simp [toStage])
      simpa [toStage] using key

end GLCoherent
