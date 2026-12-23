import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.Homology.ExtClassBaerSum

/-!
# The first Chern class of a product of line bundles

If a pairing of line bundles `L × L' → L''` takes pairs of frames to frames, as the tensor product
does, then `c₁(L'') = c₁(L) + c₁(L')`: the logarithmic derivative turns the product of two changes
of frame into the sum. So the class of the determinant line on a family that splits off the
diagonal acts as a derivation.

* `ClassicalLanglands.IsFramePairing`: the hypothesis on the pairing.
* `ClassicalLanglands.chernClass_eq_add`: additivity.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {L L' L'' : X.left.Modules}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

/-- A pairing of sections that is natural, homogeneous in each variable, and takes frames to
frames. -/
structure IsFramePairing (β : ∀ V : X.left.Opens, Γ(L, V) → Γ(L', V) → Γ(L'', V)) : Prop where
  /-- Restriction commutes with the pairing. -/
  map_apply : ∀ {V W : X.left.Opens} (h : W ≤ V) (a : Γ(L, V)) (b : Γ(L', V)),
    L''.presheaf.map (homOfLE h).op (β V a b) =
      β W (L.presheaf.map (homOfLE h).op a) (L'.presheaf.map (homOfLE h).op b)
  /-- The pairing is homogeneous. -/
  smul_smul_apply : ∀ {V : X.left.Opens} (r s : Γ(X.left, V)) (a : Γ(L, V)) (b : Γ(L', V)),
    β V (r • a) (s • b) = (r * s) • β V a b
  /-- Two frames give a frame. -/
  isFrame : ∀ {V : X.left.Opens} (a : Γ(L, V)) (b : Γ(L', V)),
    IsFrame L a → IsFrame L' b → IsFrame L'' (β V a b)

variable {β : ∀ V : X.left.Opens, Γ(L, V) → Γ(L', V) → Γ(L'', V)} (hβ : IsFramePairing β)

/-- The frame of the product at a pair of frames on one open. -/
def IsFramePairing.frame {U : X.left.Opens} (c : Frame L U) (c' : Γ(L', c.support.1))
    (hc' : IsFrame L' c') : Frame L'' U :=
  Frame.mk c.support c.le (β c.support.1 c.vec c') (hβ.isFrame _ _ c.isFrame hc')

variable [CharZero k]

/-- The difference of the values at a frame of the product and at its two factors. -/
def IsFramePairing.defectAt {U : X.left.Opens} (p : logExtensionSections X L'' U)
    (p₁ : logExtensionSections X L U) (p₂ : logExtensionSections X L' U) (c : Frame L U)
    (c' : Γ(L', c.support.1)) (hc' : IsFrame L' c') : Γ(X.left, c.support.1) :=
  let v : Γ(X.left, c.support.1) := (p.1.1 (hβ.frame c c' hc')).fn
  let v₁ : Γ(X.left, c.support.1) := (p₁.1.1 c).fn
  let v₂ : Γ(X.left, c.support.1) := (p₂.1.1 (Frame.mk c.support c.le c' hc')).fn
  v - v₁ - v₂

/-- The defect of three sums. -/
theorem IsFramePairing.defectAt_add {U : X.left.Opens} (p q : logExtensionSections X L'' U)
    (p₁ q₁ : logExtensionSections X L U) (p₂ q₂ : logExtensionSections X L' U) (c : Frame L U)
    (c' : Γ(L', c.support.1)) (hc' : IsFrame L' c') :
    hβ.defectAt (p + q) (p₁ + q₁) (p₂ + q₂) c c' hc' =
      hβ.defectAt p p₁ p₂ c c' hc' + hβ.defectAt q q₁ q₂ c c' hc' := by
  have key : ∀ a b a₁ b₁ a₂ b₂ : Γ(X.left, c.support.1),
      a + b - (a₁ + b₁) - (a₂ + b₂) = (a - a₁ - a₂) + (b - b₁ - b₂) := by intros; abel
  exact key _ _ _ _ _ _

set_option synthInstance.maxHeartbeats 400000 in
/-- The defect of three multiples by one operator. -/
theorem IsFramePairing.defectAt_smul {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (p : logExtensionSections X L'' U) (p₁ : logExtensionSections X L U)
    (p₂ : logExtensionSections X L' U) (c : Frame L U) (c' : Γ(L', c.support.1))
    (hc' : IsFrame L' c') :
    hβ.defectAt (Q • p) (Q • p₁) (Q • p₂) c c' hc' =
      Q.1 ⟨c.support.1, c.le⟩ (hβ.defectAt p p₁ p₂ c c' hc') := by
  have key : ∀ (F : Module.End k Γ(X.left, c.support.1)) (a a₁ a₂ : Γ(X.left, c.support.1)),
      F a - F a₁ - F a₂ = F (a - a₁ - a₂) := by intros; rw [map_sub, map_sub]
  exact key _ _ _ _

include hβ in
/-- The difference does not depend on the frames and is compatible with restriction. -/
theorem IsFramePairing.defectAt_restrict {U : X.left.Opens} {p : logExtensionSections X L'' U}
    {p₁ : logExtensionSections X L U} {p₂ : logExtensionSections X L' U}
    (e₁ : p₁.1.2 = p.1.2) (e₂ : p₂.1.2 = p.1.2) (c d : Frame L U) (c' : Γ(L', c.support.1))
    (hc' : IsFrame L' c') (d' : Γ(L', d.support.1)) (hd' : IsFrame L' d')
    (h : d.support.1 ≤ c.support.1) :
    hβ.defectAt p p₁ p₂ d d' hd' = restrictSections X h (hβ.defectAt p p₁ p₂ c c' hc') := by
  obtain ⟨g, hg⟩ := IsFrame.exists_unit (c.isFrame.map h) d.isFrame
  obtain ⟨g', hg'⟩ := IsFrame.exists_unit (hc'.map h) hd'
  have key : ∀ (r : Γ(X.left, c.support.1) →+ Γ(X.left, d.support.1))
      (a a₁ a₂ : Γ(X.left, c.support.1)) (b b₁ b₂ l₁ l₂ : Γ(X.left, d.support.1)),
      b = r a + (l₁ + l₂) → b₁ = r a₁ + l₁ → b₂ = r a₂ + l₂ →
        b - b₁ - b₂ = r (a - a₁ - a₂) := by
    intro r a a₁ a₂ b b₁ b₂ l₁ l₂ hb hb₁ hb₂
    rw [hb, hb₁, hb₂, map_sub, map_sub]
    abel
  refine key (restrictSections X h).toRingHom.toAddMonoidHom _ _ _ _ _ _
    (logDerivative g (operatorAt p.1.2 d.support d.le))
    (logDerivative g' (operatorAt p.1.2 d.support d.le)) ?_ ?_ ?_
  · have h₀ := logExtensionSections_transition p.2 (hβ.frame c c' hc') (hβ.frame d d' hd') h
      (g * g') (by
        show β d.support.1 d.vec d' = ((g * g' : Γ(X.left, d.support.1)ˣ) :
          Γ(X.left, d.support.1)) • L''.presheaf.map (homOfLE h).op (β c.support.1 c.vec c')
        rw [hβ.map_apply h, Units.val_mul, ← hβ.smul_smul_apply, ← hg, ← hg'])
    exact h₀.trans (congrArg _ (logDerivative_mul g g' (operatorAt p.1.2 d.support d.le)))
  · have h₁ := logExtensionSections_transition p₁.2 c d h g hg
    rw [e₁] at h₁
    exact h₁
  · have h₂ := logExtensionSections_transition p₂.2 (Frame.mk c.support c.le c' hc')
      (Frame.mk d.support d.le d' hd') h g' hg'
    rw [e₂] at h₂
    exact h₂

include hβ in
/-- The differences glue to one function. -/
theorem IsFramePairing.existsUnique_defect (hL : HasFrames L) (hL' : HasFrames L')
    {U : X.left.Opens} (p : logExtensionSections X L'' U) (p₁ : logExtensionSections X L U)
    (p₂ : logExtensionSections X L' U) (e₁ : p₁.1.2 = p.1.2) (e₂ : p₂.1.2 = p.1.2) :
    ∃! t : Γ(X.left, U), ∀ (c : Frame L U) (c' : Γ(L', c.support.1)) (hc' : IsFrame L' c'),
      restrictSections X c.le t = hβ.defectAt p p₁ p₂ c c' hc' := by
  let I := Σ c : Frame L U, {c' : Γ(L', c.support.1) // IsFrame L' c'}
  have hcov : U ≤ iSup fun i : I => i.1.support.1 := fun x hx => by
    obtain ⟨c, hc⟩ := hL.exists_frame hx
    obtain ⟨c', hc'⟩ := hL'.exists_frame hc
    exact Opens.mem_iSup.2
      ⟨⟨c.restrict c'.support c'.le (c'.le.trans c.le), c'.vec, c'.isFrame⟩, hc'⟩
  have hcompat : ∀ i j : I, restrictSections X (inf_le_left : i.1.support.1 ⊓ j.1.support.1 ≤ _)
      (hβ.defectAt p p₁ p₂ i.1 i.2.1 i.2.2) =
      restrictSections X (inf_le_right : i.1.support.1 ⊓ j.1.support.1 ≤ _)
        (hβ.defectAt p p₁ p₂ j.1 j.2.1 j.2.2) := by
    intro i j
    refine eq_of_restrictSections_eq X
      (fun T : {T : X.left.affineOpens // T.1 ≤ i.1.support.1 ⊓ j.1.support.1} => T.1.1)
      (fun T => T.2) (fun z hz => ?_) _ _ fun T => ?_
    · obtain ⟨W, hW, hzW, hWle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hz
      exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hWle⟩, hzW⟩
    · have hi : T.1.1 ≤ i.1.support.1 := T.2.trans inf_le_left
      have hj : T.1.1 ≤ j.1.support.1 := T.2.trans inf_le_right
      have key := fun (l : I) (hl : T.1.1 ≤ l.1.support.1) =>
        hβ.defectAt_restrict e₁ e₂ l.1 (i.1.restrict T.1 hi (hi.trans i.1.le)) l.2.1 l.2.2
          (L'.presheaf.map (homOfLE hi).op i.2.1) (i.2.2.map hi) hl
      exact (restrictSections_restrictSections X _ T.2 _).trans ((key i hi).symm.trans
        ((key j hj).trans (restrictSections_restrictSections X _ T.2 _).symm))
  obtain ⟨t, ht, huniq⟩ := X.left.sheaf.existsUnique_gluing' (fun i : I => i.1.support.1) U
    (fun i => homOfLE i.1.le) hcov (fun i => hβ.defectAt p p₁ p₂ i.1 i.2.1 i.2.2)
    fun i j => hcompat i j
  exact ⟨t, fun c c' hc' => ht ⟨c, c', hc'⟩, fun s hs => huniq s fun i => hs i.1 i.2.1 i.2.2⟩

include hβ in
/-- **Additivity**: the class of a product of line bundles is the sum of their classes. -/
theorem chernClass_eq_add (hL : HasFrames L) (hL' : HasFrames L') (hL'' : HasFrames L'') :
    chernClass X L'' hL'' = chernClass X L hL + chernClass X L' hL' := by
  let := SheafOfModules.hasExt (differentialOperatorSheaf X)
  let g₁ := logExtensionToAugmentation X L
  let g₂ := logExtensionToAugmentation X L'
  let g := logExtensionToAugmentation X L''
  let P := pullback (pullback.fst g₁ g₂ ≫ g₁) g
  let q : P ⟶ logExtension X L'' := pullback.snd _ _
  let q₁ : P ⟶ logExtension X L := pullback.fst _ _ ≫ pullback.fst g₁ g₂
  let q₂ : P ⟶ logExtension X L' := pullback.fst _ _ ≫ pullback.snd g₁ g₂
  have hq₁ : q₁ ≫ g₁ = q ≫ g := by simp only [q₁, q, Category.assoc]; exact pullback.condition
  have hq₂ : q₂ ≫ g₂ = q ≫ g := by
    rw [← hq₁]
    simp only [q₁, q₂, Category.assoc, pullback.condition]
  let s : ∀ U, (P.val.obj U) → logExtensionSections X L'' U.unop := fun U z => (q.val.app U).hom z
  let s₁ : ∀ U, (P.val.obj U) → logExtensionSections X L U.unop := fun U z => (q₁.val.app U).hom z
  let s₂ : ∀ U, (P.val.obj U) → logExtensionSections X L' U.unop := fun U z => (q₂.val.app U).hom z
  have e₁ : ∀ U z, (s₁ U z).1.2 = (s U z).1.2 := fun U z =>
    congrArg (fun φ : P ⟶ augmentationIdeal X =>
      ((φ.val.app U).hom z : augmentationSections X U.unop).1) hq₁
  have e₂ : ∀ U z, (s₂ U z).1.2 = (s U z).1.2 := fun U z =>
    congrArg (fun φ : P ⟶ augmentationIdeal X =>
      ((φ.val.app U).hom z : augmentationSections X U.unop).1) hq₂
  choose t ht htuniq using fun U z =>
    hβ.existsUnique_defect hL hL' (s U z) (s₁ U z) (s₂ U z) (e₁ U z) (e₂ U z)
  let δ : P ⟶ structureModule X := ⟨{
    app := fun U => ModuleCat.ofHom (Y := (structurePresheafModule X).obj U)
      { toFun := fun z => (t U z : Γ(X.left, U.unop))
        map_add' := fun z w => (htuniq U (z + w) _ fun c c' hc' => by
          refine (_root_.map_add (restrictSections X c.le) (t U z) (t U w)).trans ?_
          refine (congrArg₂ (· + ·) (ht U z c c' hc') (ht U w c c' hc')).trans ?_
          simp only [s, s₁, s₂, map_add]
          exact (hβ.defectAt_add _ _ _ _ _ _ c c' hc').symm).symm
        map_smul' := fun Q z => (htuniq U (Q • z) _ fun c c' hc' => by
          refine ((Q : differentialOperatorsOn X U.unop).2.1 ⟨U.unop, le_rfl⟩ ⟨c.support.1, c.le⟩
            c.le (t U z)).trans ?_
          refine (congrArg _ (ht U z c c' hc')).trans ?_
          simp only [s, s₁, s₂, map_smul]
          exact (hβ.defectAt_smul _ _ _ _ c c' hc').symm).symm }
    naturality := fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun z => by
      refine (htuniq V ((P.val.map i).hom z) (restrictSections X i.unop.le (t U z))
        fun c c' hc' => ?_).symm
      refine (restrictSections_restrictSections X i.unop.le c.le (t U z)).trans
        ((ht U z (c.widen i.unop.le) c' hc').trans ?_)
      have n : s V ((P.val.map i).hom z) = restrictLogExtension X L'' i.unop.le (s U z) :=
        PresheafOfModules.naturality_apply q.val i z
      have n₁ : s₁ V ((P.val.map i).hom z) = restrictLogExtension X L i.unop.le (s₁ U z) :=
        PresheafOfModules.naturality_apply q₁.val i z
      have n₂ : s₂ V ((P.val.map i).hom z) = restrictLogExtension X L' i.unop.le (s₂ U z) :=
        PresheafOfModules.naturality_apply q₂.val i z
      rw [n, n₁, n₂]
      rfl) }⟩
  have key := (logSequence_shortExact X L'' hL'').extClass_eq_add_of_defect
    (logSequence_shortExact X L hL) (logSequence_shortExact X L' hL') δ
    (fun {Z} z a a₁ a₂ ha ha₁ ha₂ => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun x => by
        refine (htuniq U ((z.val.app U).hom x) _ fun c c' hc' => ?_).symm
        have h₀ := congrArg (fun φ : Z ⟶ logExtension X L'' =>
          ((φ.val.app U).hom x : logExtensionSections X L'' U.unop)) ha
        have h₁ := congrArg (fun φ : Z ⟶ logExtension X L =>
          ((φ.val.app U).hom x : logExtensionSections X L U.unop)) ha₁
        have h₂ := congrArg (fun φ : Z ⟶ logExtension X L' =>
          ((φ.val.app U).hom x : logExtensionSections X L' U.unop)) ha₂
        have key : ∀ (r : Γ(X.left, U.unop) →+ Γ(X.left, c.support.1))
            (a a₁ a₂ : Γ(X.left, U.unop)) (v v₁ v₂ : Γ(X.left, c.support.1)),
            r a = v → r a₁ = v₁ → r a₂ = v₂ → r (a - a₁ - a₂) = v - v₁ - v₂ := by
          intro r a a₁ a₂ v v₁ v₂ hv hv₁ hv₂
          rw [map_sub, map_sub, hv, hv₁, hv₂]
        exact key (restrictSections X c.le).toRingHom.toAddMonoidHom
          ((a.val.app U).hom x) ((a₁.val.app U).hom x) ((a₂.val.app U).hom x) _ _ _
          (congrArg (fun r : logExtensionSections X L'' U.unop =>
            (r.1.1 (hβ.frame c c' hc')).fn) h₀).symm
          (congrArg (fun r : logExtensionSections X L U.unop => (r.1.1 c).fn) h₁).symm
          (congrArg (fun r : logExtensionSections X L' U.unop =>
            (r.1.1 (Frame.mk c.support c.le c' hc')).fn) h₂).symm)))
  exact (congrArg (fun e => (augmentationSequence_shortExact X).extClass.comp e rfl) key).trans
    ((augmentationSequence_shortExact X).extClass.comp_add _ _ rfl)

end ClassicalLanglands
