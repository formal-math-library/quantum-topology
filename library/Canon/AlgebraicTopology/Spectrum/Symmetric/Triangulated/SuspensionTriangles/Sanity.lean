import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated.SuspensionTriangles

open CategoryTheory CartesianMonoidalCategory

universe u

namespace SSet.SymmetricSpectrum.TriangulatedSanity

open Localization

variable {D : Type*} [Category* D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)
  [L.IsLocalization stableEquivalences]

section Suspension

variable (T : SuspensionData.{u})

/-- `Σ(γX) ≅ γ(S¹ ∧ X)`: on objects the suspension is `S¹ ∧ −`. -/
theorem suspension_obj_iso (X : SSet.SymmetricSpectrum.{u}) :
    Nonempty ((T.suspension L).obj (L.obj X) ≅ L.obj (T.susp.obj X)) :=
  ⟨(Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.suspension L)).app X⟩

/-- `Σ(γf) = e_Y⁻¹ ∘ γ(S¹ ∧ f) ∘ e_X` for the identification `e : Σ ∘ γ ≅ γ ∘ (S¹ ∧ −)`. -/
theorem suspension_map {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    (T.suspension L).map (L.map f) =
      (Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.suspension L)).hom.app X ≫
        L.map (T.susp.map f) ≫
          (Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.suspension L)).inv.app Y :=
  (NatIso.naturality_2 (Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.suspension L)) f).symm

/-- `S¹ ∧ 𝟙_X = 𝟙_{S¹ ∧ X}`: `suspensionHom` is the identity on identities. -/
theorem suspensionHom_id (X : SSet.SymmetricSpectrum.{u}) :
    suspensionHom (𝟙 X) = 𝟙 X.suspension := by
  refine SymmetricSpectrum.Hom.ext (funext fun n => ?_)
  ext k x
  induction x using Quotient.ind
  rfl

/-- `S¹ ∧ (g ∘ f) = (S¹ ∧ g) ∘ (S¹ ∧ f)`: `suspensionHom` respects composition. -/
theorem suspensionHom_comp {X Y Z : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    suspensionHom (f ≫ g) = suspensionHom f ≫ suspensionHom g := by
  refine SymmetricSpectrum.Hom.ext (funext fun n => ?_)
  ext k x
  induction x using Quotient.ind
  rfl

/-- `Σ(γf) = e_Y⁻¹ ∘ γ(S¹ ∧ f) ∘ e_X` with `S¹ ∧ f` the levelwise map `(x, s) ↦ (fₙ x, s)`
(`suspensionHom f`), read through `S¹ ∧ X = susp X`: the suspension is `S¹ ∧ −` on morphisms.
No term of `SuspensionData` is built (Proposition I.4.29 is not proved here). -/
theorem suspension_map_suspensionHom {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    (T.suspension L).map (L.map f) =
      (Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.suspension L)).hom.app X ≫
        L.map (eqToHom (T.susp_obj X) ≫ suspensionHom f ≫ eqToHom (T.susp_obj Y).symm) ≫
          (Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.suspension L)).inv.app Y :=
  by rw [← T.susp_map f]; exact suspension_map L T f

/-- Uniqueness: every functor `F : SHC → SHC` with `F ∘ γ ≅ γ ∘ (S¹ ∧ −)` is isomorphic to `Σ`. -/
theorem suspension_unique (F : D ⥤ D) (e : L ⋙ F ≅ T.susp ⋙ L) :
    Nonempty (F ≅ T.suspension L) :=
  letI : Lifting L stableEquivalences (T.susp ⋙ L) F := ⟨e⟩
  ⟨liftNatIso L stableEquivalences (T.susp ⋙ L) (T.susp ⋙ L) F (T.suspension L) (Iso.refl _)⟩

/-- `S¹ ∧ ∗ ≅ ∗`, every level of `S¹ ∧ ∗` being the collapsed basepoint. -/
def suspensionTrivialIso : trivial.{u}.suspension ≅ trivial.{u} where
  hom := toTrivial _
  inv := fromTrivial _
  hom_inv_id := SymmetricSpectrum.Hom.ext (funext fun _ => by
    ext k x
    induction x using Quotient.ind
    exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
  inv_hom_id := SymmetricSpectrum.Hom.ext (funext fun _ => toUnit_unique _ _)

/-- Degenerate case: `Σ(γ∗) ≅ γ∗`, the suspension of the trivial spectrum is trivial. -/
theorem suspension_trivial :
    Nonempty ((T.suspension L).obj (L.obj trivial.{u}) ≅ L.obj trivial.{u}) :=
  ⟨(Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.suspension L)).app trivial ≪≫
    L.mapIso (eqToIso (T.susp_obj trivial) ≪≫ suspensionTrivialIso)⟩

end Suspension

section Desuspension

variable (T : DesuspensionData.{u})

/-- `γ(λ̂) : γ(S¹ ∧ .A) ≅ γ(A)`, natural in `A`. -/
noncomputable def lamIso : (T.ind ⋙ T.susp) ⋙ L ≅ L :=
  haveI : ∀ A, IsIso ((Functor.whiskerRight T.lam L).app A) := fun A =>
    Localization.inverts L stableEquivalences _ (T.isStableEquivalence_lam A)
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerRight T.lam L)
  asIso (Functor.whiskerRight T.lam L) ≪≫ Functor.leftUnitor L

/-- `Σ⁻¹(γX) ≅ γ(.X)`: on objects the desuspension is the induction functor. -/
theorem desuspension_obj_iso (X : SSet.SymmetricSpectrum.{u}) :
    Nonempty ((T.desuspension L).obj (L.obj X) ≅ L.obj (T.ind.obj X)) :=
  ⟨(Lifting.iso L stableEquivalences (T.ind ⋙ L) (T.desuspension L)).app X⟩

/-- `Σ ∘ Σ⁻¹ ≅ Id` on `SHC`, induced by `λ̂ : S¹ ∧ .A → A`. -/
theorem desuspension_comp_suspension :
    Nonempty (T.desuspension L ⋙ T.toSuspensionData.suspension L ≅ 𝟭 D) :=
  letI : Lifting L stableEquivalences ((T.ind ⋙ T.susp) ⋙ L)
      (T.desuspension L ⋙ T.toSuspensionData.suspension L) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Lifting.iso L stableEquivalences (T.ind ⋙ L) (T.desuspension L)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T.ind
        (Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.toSuspensionData.suspension L))⟩
  ⟨liftNatIso L stableEquivalences ((T.ind ⋙ T.susp) ⋙ L) L
    (T.desuspension L ⋙ T.toSuspensionData.suspension L) (𝟭 D) (lamIso L T)⟩

/-- `Σ⁻¹ ∘ Σ ≅ Id` on `SHC`, induced by `.(S¹ ∧ A) ≅ S¹ ∧ .A` and `λ̂`. -/
theorem suspension_comp_desuspension :
    Nonempty (T.toSuspensionData.suspension L ⋙ T.desuspension L ≅ 𝟭 D) :=
  letI : Lifting L stableEquivalences ((T.susp ⋙ T.ind) ⋙ L)
      (T.toSuspensionData.suspension L ⋙ T.desuspension L) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Lifting.iso L stableEquivalences (T.susp ⋙ L) (T.toSuspensionData.suspension L)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T.susp
        (Lifting.iso L stableEquivalences (T.ind ⋙ L) (T.desuspension L))⟩
  ⟨liftNatIso L stableEquivalences ((T.susp ⋙ T.ind) ⋙ L) L
    (T.toSuspensionData.suspension L ⋙ T.desuspension L) (𝟭 D)
    (Functor.isoWhiskerRight T.indSuspIso L ≪≫ lamIso L T)⟩

end Desuspension

namespace Cofiber

variable (T : CofiberData.{u}) (S : D ⥤ D)
  [Lifting L stableEquivalences (T.susp ⋙ L) S] {A B : SSet.SymmetricSpectrum.{u}}
  (j : A ⟶ B) (hj : ∀ n, Mono (Hom.app j n))

/-- `δ(j) ∘ γ(0 ∪ q) = γ(p)` (through `γ(S¹ ∧ A) ≅ ΣγA`), which determines `δ(j)`. -/
theorem collapse_connecting :
    L.map (T.collapse.app (Arrow.mk j)) ≫ T.connecting L S j hj =
      L.map (T.coneProj.app (Arrow.mk j)) ≫
        (Lifting.iso L stableEquivalences (T.susp ⋙ L) S).inv.app A := by
  simp only [CofiberData.connecting]
  exact (Localization.isoOfHom L stableEquivalences _ _).hom_inv_id_assoc _

/-- `δ(j) ∘ γ(q) : B → ΣA` factors through the trivial spectrum `γ(∗)`. -/
theorem quotMap_connecting : ∃ g : B ⟶ SSet.SymmetricSpectrum.trivial.{u},
    L.map (T.quotMap.app (Arrow.mk j)) ≫ T.connecting L S j hj =
      L.map g ≫ L.map (fromTrivial _) ≫
        (Lifting.iso L stableEquivalences (T.susp ⋙ L) S).inv.app A := by
  have h2 : L.map (T.coneIncl.app (Arrow.mk j)) ≫ L.map (T.coneProj.app (Arrow.mk j)) =
      L.map (toTrivial B) ≫ L.map (fromTrivial _) := by
    rw [← L.map_comp, ← L.map_comp]
    exact congrArg L.map (T.isPushout_coneProj (Arrow.mk j)).w
  refine ⟨toTrivial B, ?_⟩
  rw [← NatTrans.congr_app T.coneIncl_collapse (Arrow.mk j), NatTrans.comp_app, L.map_comp,
    Category.assoc, collapse_connecting]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (Category.assoc _ _ _))

/-- Naturality: for a square `(α, β) = sq : j → j'` of monomorphisms, `Σγ(α) ∘ δ(j) =
δ(j') ∘ γ(β/α)`, with `β/α` the induced map of quotients. -/
theorem connecting_natural {A' B' : SSet.SymmetricSpectrum.{u}} (j' : A' ⟶ B')
    (hj' : ∀ n, Mono (Hom.app j' n)) (sq : Arrow.mk j ⟶ Arrow.mk j') :
    T.connecting L S j hj ≫ S.map (L.map sq.left) =
      L.map (T.quot.map sq) ≫ T.connecting L S j' hj' := by
  have := Localization.inverts L stableEquivalences _
    (T.isStableEquivalence_collapse (Arrow.mk j) hj)
  rw [← cancel_epi (L.map (T.collapse.app (Arrow.mk j))), ← Category.assoc,
    collapse_connecting, ← L.map_comp_assoc, ← T.collapse.naturality, L.map_comp_assoc,
    collapse_connecting]
  have he := (Lifting.iso L stableEquivalences (T.susp ⋙ L) S).inv.naturality sq.left
  exact (Category.assoc _ _ _).trans ((congrArg (L.map _ ≫ ·) he.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((L.map_comp _ _).symm.trans ((congrArg L.map (T.coneProj.naturality sq).symm).trans
        (L.map_comp _ _)))).trans (Category.assoc _ _ _))))

/-- For `j = 𝟙_A` the quotient `B/A = A/A` is the trivial spectrum. -/
noncomputable def quotIdIso (A : SSet.SymmetricSpectrum.{u}) :
    T.quot.obj (Arrow.mk (𝟙 A)) ≅ trivial.{u} :=
  haveI := (T.isPushout_quotMap (Arrow.mk (𝟙 A))).isIso_inr_of_isIso
    (inst := inferInstanceAs (IsIso (𝟙 A)))
  (asIso (fromTrivial (T.quot.obj (Arrow.mk (𝟙 A))))).symm

/-- Degenerate case: `A/A ≅ ∗`. -/
theorem quot_id (A : SSet.SymmetricSpectrum.{u}) :
    Nonempty (T.quot.obj (Arrow.mk (𝟙 A)) ≅ trivial.{u}) :=
  ⟨quotIdIso T A⟩

/-- Degenerate case: `δ(𝟙_A) : γ(A/A) → ΣγA` factors through `γ(∗)` (it is zero). -/
theorem connecting_id (A : SSet.SymmetricSpectrum.{u}) (h : ∀ n, Mono (Hom.app (𝟙 A) n)) :
    ∃ g : T.quot.obj (Arrow.mk (𝟙 A)) ⟶ trivial.{u},
      T.connecting L S (𝟙 A) h = L.map g ≫ L.map (fromTrivial _) ≫
        (Lifting.iso L stableEquivalences (T.susp ⋙ L) S).inv.app A := by
  refine ⟨(quotIdIso T A).hom, ?_⟩
  have hq : fromTrivial (T.quot.obj (Arrow.mk (𝟙 A))) =
      fromTrivial (T.cone.obj (Arrow.mk (𝟙 A))) ≫ T.collapse.app (Arrow.mk (𝟙 A)) :=
    SymmetricSpectrum.Hom.ext (funext fun n => ((T.collapse.app _).base n).symm)
  have hp : fromTrivial (T.cone.obj (Arrow.mk (𝟙 A))) ≫ T.coneProj.app (Arrow.mk (𝟙 A)) =
      fromTrivial (T.susp.obj A) :=
    SymmetricSpectrum.Hom.ext (funext fun n => (T.coneProj.app _).base n)
  have hinv : (quotIdIso T A).inv = fromTrivial _ := rfl
  rw [← Category.id_comp (T.connecting L S (𝟙 A) h), ← L.map_id,
    ← (quotIdIso T A).hom_inv_id, hinv, hq, L.map_comp, L.map_comp, Category.assoc,
    Category.assoc, collapse_connecting]
  exact congrArg (L.map (quotIdIso T A).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((L.map_comp _ _).symm.trans (congrArg L.map hp))))

/-- `γ(q) ∘ γ(j) : A → B/A` factors through the trivial spectrum `γ(∗)`. -/
theorem elementaryTriangle_mor₁_mor₂ : ∃ g : A ⟶ SSet.SymmetricSpectrum.trivial.{u},
    (T.elementaryTriangle L S j hj).mor₁ ≫ (T.elementaryTriangle L S j hj).mor₂ =
      L.map g ≫ L.map (fromTrivial _) := by
  exact ⟨toTrivial A, ((L.map_comp _ _).symm.trans
    (congrArg L.map (T.isPushout_quotMap (Arrow.mk j)).w)).trans (L.map_comp _ _)⟩

/-- The mapping-cone triangle `A → B → C(j) → ΣA` (`γ(j)`, `γ(i)`, `γ(p)`). -/
noncomputable def coneTriangle : Pretriangulated.EndoTriangle S where
  obj₁ := L.obj A
  obj₂ := L.obj B
  obj₃ := L.obj (T.cone.obj (Arrow.mk j))
  mor₁ := L.map j
  mor₂ := L.map (T.coneIncl.app (Arrow.mk j))
  mor₃ := L.map (T.coneProj.app (Arrow.mk j)) ≫
    (Lifting.iso L stableEquivalences (T.susp ⋙ L) S).inv.app A

/-- The elementary triangle of `j` is isomorphic to its mapping-cone triangle, via `γ(0 ∪ q)`. -/
noncomputable def coneTriangleIso : coneTriangle L T S j ≅ T.elementaryTriangle L S j hj :=
  have hq : L.map (T.quotMap.app (Arrow.mk j)) =
      L.map (T.coneIncl.app (Arrow.mk j)) ≫ L.map (T.collapse.app (Arrow.mk j)) :=
    (congrArg L.map (NatTrans.congr_app T.coneIncl_collapse (Arrow.mk j))).symm.trans
      (L.map_comp _ _)
  { hom :=
      { hom₁ := 𝟙 _
        hom₂ := 𝟙 _
        hom₃ := L.map (T.collapse.app (Arrow.mk j))
        comm₁ := by
          simp only [coneTriangle, CofiberData.elementaryTriangle, Category.comp_id,
            Category.id_comp]
        comm₂ := hq.symm.trans (Category.id_comp _).symm
        comm₃ := (congrArg (fun φ => (coneTriangle L T S j).mor₃ ≫ φ) (S.map_id _)).trans
          ((Category.comp_id _).trans (collapse_connecting L T S j hj).symm) }
    inv :=
      { hom₁ := 𝟙 _
        hom₂ := 𝟙 _
        hom₃ := (Localization.isoOfHom L stableEquivalences _
          (T.isStableEquivalence_collapse _ hj)).inv
        comm₁ := by
          simp only [coneTriangle, CofiberData.elementaryTriangle, Category.comp_id,
            Category.id_comp]
        comm₂ := by
          refine (congrArg (· ≫ _) hq).trans ?_
          simp only [coneTriangle, Category.assoc, Localization.isoOfHom_hom_inv_id,
            Category.comp_id]
          exact (Category.id_comp _).symm
        comm₃ := (congrArg (fun φ => (T.elementaryTriangle L S j hj).mor₃ ≫ φ)
          (S.map_id _)).trans (Category.comp_id _) }
    hom_inv_id := Pretriangulated.EndoTriangle.Hom.ext (Category.comp_id _) (Category.comp_id _)
      (Localization.isoOfHom_hom_inv_id L stableEquivalences _
        (T.isStableEquivalence_collapse _ hj))
    inv_hom_id := Pretriangulated.EndoTriangle.Hom.ext (Category.comp_id _) (Category.comp_id _)
      (Localization.isoOfHom_inv_hom_id L stableEquivalences _
        (T.isStableEquivalence_collapse _ hj)) }

/-- The elementary triangle of `j` is isomorphic to its mapping-cone triangle. -/
theorem elementaryTriangle_iso_coneTriangle :
    Nonempty (coneTriangle L T S j ≅ T.elementaryTriangle L S j hj) :=
  ⟨coneTriangleIso L T S j hj⟩

/-- Every elementary distinguished triangle is distinguished. -/
theorem elementaryTriangle_mem :
    T.elementaryTriangle L S j hj ∈ T.distinguishedTriangles L S :=
  ⟨A, B, j, hj, ⟨Iso.refl _⟩⟩

/-- Distinguished triangles are closed under isomorphism of triangles. -/
theorem mem_of_iso {Δ Δ' : Pretriangulated.EndoTriangle S} (e : Δ ≅ Δ')
    (h : Δ' ∈ T.distinguishedTriangles L S) : Δ ∈ T.distinguishedTriangles L S := by
  obtain ⟨A, B, j, hj, ⟨e'⟩⟩ := h
  exact ⟨A, B, j, hj, ⟨e ≪≫ e'⟩⟩

/-- The mapping-cone triangle `A → B → C(j) → ΣA` of a monomorphism is distinguished. -/
theorem coneTriangle_mem (hmono : ∀ n, Mono (Hom.app j n)) :
    coneTriangle L T S j ∈ T.distinguishedTriangles L S :=
  ⟨A, B, j, hmono, ⟨coneTriangleIso L T S j hmono⟩⟩

/-- The contractible triangle `γA --𝟙--> γA --> γ∗ --> ΣγA`. -/
noncomputable def contractible (A : SSet.SymmetricSpectrum.{u}) :
    Pretriangulated.EndoTriangle S where
  obj₁ := L.obj A
  obj₂ := L.obj A
  obj₃ := L.obj trivial.{u}
  mor₁ := 𝟙 _
  mor₂ := L.map (toTrivial A)
  mor₃ := L.map (fromTrivial (T.susp.obj A)) ≫
    (Lifting.iso L stableEquivalences (T.susp ⋙ L) S).inv.app A

/-- The contractible triangle of `A` is isomorphic to the elementary triangle of `𝟙_A`,
via `γ(∗ → A/A)` on the third vertex. -/
noncomputable def contractibleIso (A : SSet.SymmetricSpectrum.{u})
    (h : ∀ n, Mono (Hom.app (𝟙 A) n)) :
    contractible L T S A ≅ T.elementaryTriangle L S (𝟙 A) h :=
  have hq : L.map (toTrivial A) ≫ L.map (fromTrivial (T.quot.obj (Arrow.mk (𝟙 A)))) =
      L.map (T.quotMap.app (Arrow.mk (𝟙 A))) :=
    (L.map_comp _ _).symm.trans (congrArg L.map
      ((T.isPushout_quotMap (Arrow.mk (𝟙 A))).w.symm.trans (Category.id_comp _)))
  have hδ : L.map (fromTrivial (T.quot.obj (Arrow.mk (𝟙 A)))) ≫ T.connecting L S (𝟙 A) h =
      (contractible L T S A).mor₃ := by
    obtain ⟨g, hg⟩ := connecting_id L T S A h
    have h1 : fromTrivial (T.quot.obj (Arrow.mk (𝟙 A))) ≫ g = 𝟙 trivial.{u} :=
      SymmetricSpectrum.Hom.ext (funext fun _ => toUnit_unique _ _)
    rw [hg, ← L.map_comp_assoc, h1, L.map_id, Category.id_comp]
    rfl
  have hfe : L.map (fromTrivial _) ≫ L.map (quotIdIso T A).hom = 𝟙 _ :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (quotIdIso T A).inv_hom_id).trans (L.map_id _))
  have hef : L.map (quotIdIso T A).hom ≫ L.map (fromTrivial _) = 𝟙 _ :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (quotIdIso T A).hom_inv_id).trans (L.map_id _))
  { hom :=
      { hom₁ := 𝟙 _
        hom₂ := 𝟙 _
        hom₃ := L.map (fromTrivial _)
        comm₁ := by
          simp only [contractible, CofiberData.elementaryTriangle, L.map_id, Category.comp_id]
        comm₂ := hq.trans (Category.id_comp _).symm
        comm₃ := (congrArg (fun φ => (contractible L T S A).mor₃ ≫ φ) (S.map_id _)).trans
          ((Category.comp_id _).trans hδ.symm) }
    inv :=
      { hom₁ := 𝟙 _
        hom₂ := 𝟙 _
        hom₃ := L.map (quotIdIso T A).hom
        comm₁ := by
          simp only [contractible, CofiberData.elementaryTriangle, L.map_id, Category.comp_id]
        comm₂ := (congrArg (· ≫ L.map (quotIdIso T A).hom) hq.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (L.map (toTrivial A) ≫ ·) hfe).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm)))
        comm₃ := (congrArg (fun φ => (T.elementaryTriangle L S (𝟙 A) h).mor₃ ≫ φ)
          (S.map_id _)).trans ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
            ((congrArg (· ≫ T.connecting L S (𝟙 A) h) hef.symm).trans
              ((Category.assoc _ _ _).trans (congrArg (L.map (quotIdIso T A).hom ≫ ·) hδ))))) }
    hom_inv_id := Pretriangulated.EndoTriangle.Hom.ext (Category.comp_id _) (Category.comp_id _)
      hfe
    inv_hom_id := Pretriangulated.EndoTriangle.Hom.ext (Category.comp_id _) (Category.comp_id _)
      hef }

/-- Degenerate case (`j = 𝟙_A`): the elementary triangle of `𝟙_A` is isomorphic to the
contractible triangle `γA --𝟙--> γA --> γ∗ --> ΣγA`, via `γ(∗ → A/A)`. -/
theorem elementaryTriangle_id_iso_contractible (A : SSet.SymmetricSpectrum.{u})
    (h : ∀ n, Mono (Hom.app (𝟙 A) n)) :
    Nonempty (contractible L T S A ≅ T.elementaryTriangle L S (𝟙 A) h) :=
  ⟨contractibleIso L T S A h⟩

/-- Degenerate case (TR1): the contractible triangle `γA --𝟙--> γA --> γ∗ --> ΣγA` is
distinguished. -/
theorem contractible_mem (A : SSet.SymmetricSpectrum.{u}) :
    contractible L T S A ∈ T.distinguishedTriangles L S :=
  ⟨A, A, 𝟙 A, fun _ => inferInstanceAs (Mono (𝟙 _)),
    ⟨contractibleIso L T S A fun _ => inferInstanceAs (Mono (𝟙 _))⟩⟩

end Cofiber

end SSet.SymmetricSpectrum.TriangulatedSanity
