import Canon.Lemmas.ComplementaryLemmas.LogScheme.Germs

/-!
# Strict closed immersions of log schemes

For a strict closed immersion `T₀ → T` the log structure of `T₀` is the quotient of the one of `T`
by the units which are `1` on `T₀`. Strictness is defined by a universal property; the proof tests
it with the log structures that are trivial away from one point.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace ComplementaryLemmas.LogStructure

section Algebra

variable {M A : Type*} [CommMonoid M] [CommMonoid A] (h : M →* A)

/-- The congruence on a commutative monoid that identifies two elements if they differ by a unit
with image `1` under `h`. -/
def unitKernel : Con M where
  r p q := ∃ k : Mˣ, h k = 1 ∧ p = k * q
  iseqv :=
    { refl p := ⟨1, by simp, by simp⟩
      symm := by
        rintro _ q ⟨k, hk, rfl⟩
        exact ⟨k⁻¹, by simpa [hk] using (map_mul h ↑k⁻¹ ↑k).symm, by simp⟩
      trans := by
        rintro _ _ r ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
        exact ⟨k * l, by simp [hk, hl], by simp [mul_assoc]⟩ }
  mul' := by
    rintro _ q _ s ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
    exact ⟨k * l, by simp [hk, hl], by push_cast; ac_rfl⟩

/-- The map induced by `h` on the quotient by its unit kernel. -/
def unitKernelLift : (unitKernel h).Quotient →* A :=
  (unitKernel h).lift h <| by
    rintro _ q ⟨k, hk, rfl⟩
    simp [hk]

/-- If `h` reflects units and every unit of `A` is a value of `h`, then the quotient by the unit
kernel has the same units as `A`. -/
lemma bijOn_unitKernelLift (h₁ : ∀ p, IsUnit (h p) → IsUnit p)
    (h₂ : ∀ a, IsUnit a → ∃ p, h p = a) :
    Set.BijOn (unitKernelLift h) {p | IsUnit (unitKernelLift h p)} {a | IsUnit a} := by
  refine ⟨fun _ hp ↦ hp, fun p hp q hq hpq ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := (unitKernel h).mk'_surjective p
    obtain ⟨q, rfl⟩ := (unitKernel h).mk'_surjective q
    obtain ⟨p, rfl⟩ := h₁ p hp
    obtain ⟨q, rfl⟩ := h₁ q hq
    have hpq : h p = h q := hpq
    refine (unitKernel h).eq.mpr ⟨p * q⁻¹, ?_, by simp⟩
    rw [Units.val_mul, map_mul, hpq, ← map_mul, Units.mul_inv, map_one]
  · obtain ⟨p, rfl⟩ := h₂ a ha
    exact ⟨(p : (unitKernel h).Quotient), ha, rfl⟩

end Algebra

section Point

variable {X : Scheme.{u}} (x : X) {P : Type u} [CommMonoid P] (α : P →* X.presheaf.stalk x)

/-- The sections of the structure sheaf over `U` with, if the point `x` lies in `U`, an element of
the monoid `P` over their germ at `x`. -/
def pointSections (U : X.Opens) : Submonoid (Γ(X, U) × (PLift (x ∈ U) → P)) where
  carrier := {s | ∀ h : PLift (x ∈ U), α (s.2 h) = X.presheaf.germ U x h.down s.1}
  one_mem' _ := by simp
  mul_mem' hs ht h := by simp [hs h, ht h]

/-- The presheaf of monoids `U ↦ pointSections x α U`. -/
def pointMonoid : TopCat.Presheaf CommMonCat.{u} X.carrier where
  obj U := .of (pointSections x α U.unop)
  map i := CommMonCat.ofHom
    { toFun s := ⟨(X.presheaf.map i s.1.1, fun h ↦ s.1.2 ⟨i.unop.le h.down⟩), fun h ↦
        (s.2 ⟨i.unop.le h.down⟩).trans (X.presheaf.germ_res_apply i.unop x h.down s.1.1).symm⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
      map_mul' s t := Subtype.ext (Prod.ext (map_mul _ s.1.1 t.1.1) rfl) }
  map_id U := CommMonCat.hom_ext <| MonoidHom.ext fun s ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom (X.presheaf.map_id U) s.1.1) rfl
  map_comp i j := CommMonCat.hom_ext <| MonoidHom.ext fun s ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom (X.presheaf.map_comp i j) s.1.1) rfl

/-- The presheaf `pointMonoid` is a sheaf. -/
lemma isSheaf_pointMonoid : (pointMonoid x α).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ by
    obtain ⟨s, hs, huniq⟩ := TopCat.Sheaf.existsUnique_gluing X.sheaf U (fun i ↦ (sf i).1.1)
      fun i j ↦ congrArg (fun t ↦ t.1.1) (hsf i j)
    have key (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j) : (sf i).1.2 ⟨hi⟩ = (sf j).1.2 ⟨hj⟩ :=
      congrFun (congrArg (fun t ↦ t.1.2) (hsf i j)) ⟨⟨hi, hj⟩⟩
    refine ⟨⟨(s, fun h ↦ (sf (Opens.mem_iSup.mp h.down).choose).1.2
      ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩), fun h ↦ ?_⟩, fun i ↦ ?_, fun t ht ↦ ?_⟩
    · have h' := (Opens.mem_iSup.mp h.down).choose_spec
      exact ((sf _).2 ⟨h'⟩).trans ((congrArg _ (hs _).symm).trans
        (X.presheaf.germ_res_apply _ x h' s))
    · exact Subtype.ext (Prod.ext (hs i) (funext fun h ↦ key _ _ _ h.down))
    · refine Subtype.ext (Prod.ext (huniq t.1.1 fun i ↦ congrArg (fun t ↦ t.1.1) (ht i)) ?_)
      exact funext fun h ↦ congrFun (congrArg (fun t ↦ t.1.2)
        (ht (Opens.mem_iSup.mp h.down).choose)) ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩

/-- The log structure on `X` that is trivial away from the point `x` and has at `x` the monoid `P`
over the local ring, where `P` has the same units as the local ring. -/
def pointLogStructure (hα : Set.BijOn α {p | IsUnit (α p)} {a | IsUnit a}) : X.LogStructure where
  monoid := pointMonoid x α
  isSheaf := isSheaf_pointMonoid x α
  α := { app U := CommMonCat.ofHom ((MonoidHom.fst _ _).comp (pointSections x α U.unop).subtype)
         naturality _ _ _ := rfl }
  isLogStructure U := by
    refine ⟨fun _ h ↦ h, fun s hs t ht hst ↦ Subtype.ext (Prod.ext hst (funext fun h ↦ ?_)),
      fun a ha ↦ ?_⟩
    · refine hα.injOn ?_ ?_ ?_
      · change IsUnit (α _)
        rw [s.2 h]
        exact IsUnit.map _ hs
      · change IsUnit (α _)
        rw [t.2 h]
        exact IsUnit.map _ ht
      · rw [s.2 h, t.2 h]
        exact congrArg _ hst
    · have H (h : PLift (x ∈ U.unop)) := hα.surjOn (IsUnit.map (X.presheaf.germ _ x h.down).hom ha)
      exact ⟨⟨(a, fun h ↦ (H h).choose), fun h ↦ (H h).choose_spec.2⟩, ha, rfl⟩

end Point

variable {T₀ T : Scheme.{u}} {i : T₀ ⟶ T} {L₀ : T₀.LogStructure} {L : T.LogStructure}

/-- The map of a log map on germs. -/
noncomputable def germsMap (φ : Scheme.Hom.LogMap i L₀ L) (x₀ : T₀) :
    germs L (i x₀) →* germs L₀ x₀ :=
  germsDesc L
    { pt := germs L₀ x₀
      ι :=
        { app U := CommMonCat.ofHom ((germ L₀ (U := i ⁻¹ᵁ U.unop.1) U.unop.2).comp
            (φ.hom.app (op U.unop.1)).hom)
          naturality _ V j := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦
            (congrArg (germ L₀ (U := i ⁻¹ᵁ V.unop.1) V.unop.2) (ConcreteCategory.congr_hom
              (φ.hom.naturality ((OpenNhds.inclusion (i x₀)).map j.unop).op) m)).trans
                (germ_res L₀ ((Opens.map i.base).map
                  ((OpenNhds.inclusion (i x₀)).map j.unop)) V.unop.2 _) } }

/-- The map on germs on the germ of a section. -/
lemma germsMap_germ (φ : Scheme.Hom.LogMap i L₀ L) {x₀ : T₀} {U : T.Opens} (hx : i x₀ ∈ U)
    (m : L.monoid.obj (op U)) :
    germsMap φ x₀ (germ L hx m) = germ L₀ (U := i ⁻¹ᵁ U) hx (φ.hom.app (op U) m) :=
  germsDesc_germ ..

/-- The map on germs lies over the map of local rings. -/
lemma germsHom_germsMap (φ : Scheme.Hom.LogMap i L₀ L) (x₀ : T₀) (p : germs L (i x₀)) :
    germsHom L₀ x₀ (germsMap φ x₀ p) = i.stalkMap x₀ (germsHom L (i x₀) p) := by
  obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq L p
  rw [germsMap_germ, germsHom_germ L hx, Scheme.Hom.germ_stalkMap_apply]
  exact (germsHom_germ L₀ (U := i ⁻¹ᵁ U) hx _).trans (congrArg _ (φ.comm U m))

/-- A log map into the log structure given by a monoid at a point. -/
noncomputable def toPoint (i : T₀ ⟶ T) (L : T.LogStructure) {x₀ : T₀} {P : Type u} [CommMonoid P]
    {α : P →* T₀.presheaf.stalk x₀} (hα : Set.BijOn α {p | IsUnit (α p)} {a | IsUnit a})
    (f : germs L (i x₀) →* P) (hf : ∀ p, α (f p) = i.stalkMap x₀ (germsHom L (i x₀) p)) :
    Scheme.Hom.LogMap i (pointLogStructure x₀ α hα) L where
  hom :=
    { app U := CommMonCat.ofHom <| MonoidHom.codRestrict
        (((i.app U.unop).hom.toMonoidHom.comp (L.α.app U).hom).prod
          (MonoidHom.pi fun h ↦ f.comp (germ L h.down)))
        (pointSections x₀ α (i ⁻¹ᵁ U.unop)) fun m h ↦
          (hf _).trans ((congrArg _ (germsHom_germ L h.down m)).trans
            (Scheme.Hom.germ_stalkMap_apply i U.unop x₀ h.down _))
      naturality _ _ j := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦ Subtype.ext <| Prod.ext
        ((congrArg _ (α_res L j.unop m)).trans (ConcreteCategory.congr_hom (i.naturality j) _))
        (funext fun h ↦ congrArg f (germ_res L j.unop h.down m)) }
  comm _ _ := rfl

/-- A morphism of log structures into the one given by a monoid at a point. -/
noncomputable def toPointHom (L : T.LogStructure) {x : T} {P : Type u} [CommMonoid P]
    {α : P →* T.presheaf.stalk x} (hα : Set.BijOn α {p | IsUnit (α p)} {a | IsUnit a})
    (f : germs L x →* P) (hf : ∀ p, α (f p) = germsHom L x p) :
    L.Hom (pointLogStructure x α hα) where
  hom :=
    { app U := CommMonCat.ofHom <| MonoidHom.codRestrict
        ((L.α.app U).hom.prod (MonoidHom.pi fun h ↦ f.comp (germ L h.down)))
        (pointSections x α U.unop) fun m h ↦ (hf _).trans (germsHom_germ L h.down m)
      naturality _ _ j := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦ Subtype.ext <| Prod.ext
        (α_res L j.unop m) (funext fun h ↦ congrArg f (germ_res L j.unop h.down m)) }
  comm := rfl

/-- The map on germs at the point given by a morphism into the log structure of a monoid there. -/
noncomputable def ofPoint {x : T} {P : Type u} [CommMonoid P] {α : P →* T.presheaf.stalk x}
    {hα : Set.BijOn α {p | IsUnit (α p)} {a | IsUnit a}} (χ : L.Hom (pointLogStructure x α hα)) :
    germs L x →* P :=
  germsDesc L
    { pt := .of P
      ι :=
        { app U := CommMonCat.ofHom ((Pi.evalMonoidHom _ ⟨U.unop.2⟩).comp
            ((MonoidHom.snd _ _).comp ((pointSections x α U.unop.1).subtype.comp
              (χ.hom.app (op U.unop.1)).hom)))
          naturality _ V j := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦
            congrFun (congrArg (fun s ↦ s.1.2) (ConcreteCategory.congr_hom
              (χ.hom.naturality ((OpenNhds.inclusion x).map j.unop).op) m)) ⟨V.unop.2⟩ } }

/-- The map `ofPoint` on the germ of a section. -/
lemma ofPoint_germ {x : T} {P : Type u} [CommMonoid P] {α : P →* T.presheaf.stalk x}
    {hα : Set.BijOn α {p | IsUnit (α p)} {a | IsUnit a}} (χ : L.Hom (pointLogStructure x α hα))
    {U : T.Opens} (hx : x ∈ U) (m : L.monoid.obj (op U)) :
    ofPoint χ (germ L hx m) = (χ.hom.app (op U) m).1.2 ⟨hx⟩ :=
  germsDesc_germ ..

/-- The map `ofPoint` lies over the structure map. -/
lemma α_ofPoint {x : T} {P : Type u} [CommMonoid P] {α : P →* T.presheaf.stalk x}
    {hα : Set.BijOn α {p | IsUnit (α p)} {a | IsUnit a}} (χ : L.Hom (pointLogStructure x α hα))
    (p : germs L x) : α (ofPoint χ p) = germsHom L x p := by
  obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq L p
  rw [ofPoint_germ, germsHom_germ]
  exact ((χ.hom.app (op U) m).2 ⟨hx⟩).trans (congrArg _
    (ConcreteCategory.congr_hom (NatTrans.congr_app χ.comm (op U)) m))

/-- The germs of a log structure, up to the units which are `1` on a closed subscheme, have the same
units as the local ring of the subscheme. -/
lemma bijOn_unitKernelLift_stalkMap [IsClosedImmersion i] (L : T.LogStructure) (x₀ : T₀) :
    let h := (i.stalkMap x₀).hom.toMonoidHom.comp (germsHom L (i x₀))
    Set.BijOn (unitKernelLift h) {p | IsUnit (unitKernelLift h p)} {a | IsUnit a} := by
  refine bijOn_unitKernelLift _ (fun p hp ↦ ?_) fun a ha ↦ ?_
  · exact isUnit_of_isUnit_germsHom L p (IsLocalHom.map_nonunit (f := (i.stalkMap x₀).hom) _ hp)
  · obtain ⟨b, rfl⟩ := i.stalkMap_surjective x₀ a
    obtain ⟨p, rfl⟩ := exists_germsHom_eq L b
      (IsLocalHom.map_nonunit (f := (i.stalkMap x₀).hom) _ ha)
    exact ⟨p, rfl⟩

/-- A germ over a function which is `1` on the subscheme has image `1`. -/
lemma germsMap_eq_one {φ : Scheme.Hom.LogMap i L₀ L} {x₀ : T₀} {p : germs L (i x₀)}
    (hp : i.stalkMap x₀ (germsHom L (i x₀) p) = 1) : germsMap φ x₀ p = 1 :=
  eq_one_of_germsHom_eq_one L₀ _ (by rw [germsHom_germsMap, hp])

/-- For a strict closed immersion, two germs of the log structure have the same image exactly if
they differ by a unit with image `1`; and every germ is an image. -/
theorem germsMap_of_isStrict [IsClosedImmersion i] {φ : Scheme.Hom.LogMap i L₀ L}
    (h : φ.IsStrict) (x₀ : T₀) : Function.Surjective (germsMap φ x₀) ∧
      ∀ p q, germsMap φ x₀ p = germsMap φ x₀ q →
        ∃ k : (germs L (i x₀))ˣ, germsMap φ x₀ k = 1 ∧ p = k * q := by
  let f := (i.stalkMap x₀).hom.toMonoidHom.comp (germsHom L (i x₀))
  obtain ⟨χ, hχ, -⟩ := h _ (toPoint i L (bijOn_unitKernelLift_stalkMap L x₀) (unitKernel f).mk'
    fun _ ↦ rfl)
  have key (p : germs L (i x₀)) : ofPoint χ (germsMap φ x₀ p) = (p : (unitKernel f).Quotient) := by
    obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq L p
    rw [germsMap_germ]
    refine (ofPoint_germ χ (U := i ⁻¹ᵁ U) hx _).trans ?_
    exact (congrFun (congrArg (fun s ↦ s.1.2)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hχ (op U)) m)) ⟨hx⟩).symm
  refine ⟨fun p₀ ↦ ?_, fun p q hpq ↦ ?_⟩
  · let ρ : (unitKernel f).Quotient →* germs L₀ x₀ := (unitKernel f).lift (germsMap φ x₀) <| by
      rintro _ q ⟨k, hk, rfl⟩
      change germsMap φ x₀ _ = germsMap φ x₀ _
      rw [map_mul, germsMap_eq_one hk, one_mul]
    have hρ (p) : germsHom L₀ x₀ (ρ p) = unitKernelLift f p := by
      obtain ⟨p, rfl⟩ := (unitKernel f).mk'_surjective p
      exact germsHom_germsMap φ x₀ p
    have h' := (h _ (toPoint i L (bijOn_germsHom L₀) (germsMap φ x₀)
      (germsHom_germsMap φ x₀))).unique
      (y₁ := toPointHom L₀ (bijOn_germsHom L₀) (MonoidHom.id _) fun _ ↦ rfl)
      (y₂ := toPointHom L₀ (bijOn_germsHom L₀) (ρ.comp (ofPoint χ))
        fun p ↦ (hρ _).trans (α_ofPoint χ p)) ?_ ?_
    · obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq L₀ p₀
      obtain ⟨p, hp⟩ := (unitKernel f).mk'_surjective (ofPoint χ (germ L₀ hx m))
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) h') (op U)) m
      exact ⟨p, (congrArg ρ hp).trans (congrFun (congrArg
        (fun s : pointSections x₀ (germsHom L₀ x₀) U ↦ s.1.2) e) ⟨hx⟩).symm⟩
    · refine NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun m ↦
        Subtype.ext (Prod.ext (φ.comm U.unop m).symm (funext fun hx ↦ ?_))))
      exact germsMap_germ φ hx.down m
    · refine NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun m ↦
        Subtype.ext (Prod.ext (φ.comm U.unop m).symm (funext fun hx ↦ ?_))))
      exact (congrArg ρ ((congrArg (ofPoint χ)
        (germsMap_germ φ hx.down m)).symm.trans (key _))).symm
  · obtain ⟨k, hk, h'⟩ := (unitKernel f).eq.mp ((key p).symm.trans ((congrArg _ hpq).trans (key q)))
    exact ⟨k, germsMap_eq_one hk, h'⟩

end ComplementaryLemmas.LogStructure
