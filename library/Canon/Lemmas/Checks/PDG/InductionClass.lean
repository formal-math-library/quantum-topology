/-
The map of Grothendieck groups that a morphism of p-DG algebras induces.
-/
import Canon.Lemmas.Checks.PDG.CompactFree
import Canon.Lemmas.Checks.PDG.InductionTriangle
import Canon.Lemmas.PDG.Derived.CompactAdjunction

/-!
# Induction on Grothendieck groups

For a morphism `φ : B → A` of p-DG algebras over a field the restriction `D(A) → D(B)` preserves
direct sums (`Checks.PDGResolution.preservesColimitsOfShape_restrictDerived`). So the induction
along `φ` preserves compact objects (`Checks.PDGResolution.isCompact_of_isInduction`), and it gives
a map `K₀(B) → K₀(A)`, which for a unital `φ` takes the class of `B{r}` to that of `A{r}`
(`Checks.PDGResolution.exists_grothendieckGroup_map`).
-/

noncomputable section

open CategoryTheory Limits

namespace Checks.PDGResolution

open PDG CompactFree

section General

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂] {J : Type w}

/-- A functor between localisations preserves the coproducts of a shape if the localisations and the
functor that induces it do. -/
theorem preservesColimitsOfShape_of_iso {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} [L₂.EssSurj] {T : C₂ ⥤ C₁}
    {T' : D₂ ⥤ D₁} (sq : T ⋙ L₁ ≅ L₂ ⋙ T') [HasCoproductsOfShape J C₂]
    [PreservesColimitsOfShape (Discrete J) T] [PreservesColimitsOfShape (Discrete J) L₁]
    [PreservesColimitsOfShape (Discrete J) L₂] : PreservesColimitsOfShape (Discrete J) T' := by
  have := preservesColimitsOfShape_of_natIso (J := Discrete J) sq
  refine ⟨fun {K} => ?_⟩
  let X : J → C₂ := fun j => L₂.objPreimage (K.obj ⟨j⟩)
  let e : Discrete.functor X ⋙ L₂ ≅ K := Discrete.natIso fun j => L₂.objObjPreimageIso _
  have : PreservesColimit (Discrete.functor X ⋙ L₂) T' :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L₂ (colimit.isColimit (Discrete.functor X)))
      (isColimitOfPreserves (L₂ ⋙ T') (colimit.isColimit (Discrete.functor X)))
  exact preservesColimit_of_iso_diagram T' e

end General

section Sums

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ} (φ : AlgHom B A)

/-- The projection `m ↦ φ 1 • m`. -/
def toCut (M : Mod A) : M.carrier →ₗ[k] M.cut φ :=
  (DistribSMul.toLinearMap k M.carrier (φ.toNonUnitalAlgHom 1)).codRestrict _ fun m => by
    change φ.toNonUnitalAlgHom 1 • φ.toNonUnitalAlgHom 1 • m = φ.toNonUnitalAlgHom 1 • m
    rw [smul_smul, φ.map_one_mul]

open scoped Classical in
/-- The restriction of a direct sum is the direct sum of the restrictions. -/
theorem bijective_restrict_sum {ι : Type u} (Y : ι → Mod A) : Function.Bijective
    (Mod.sumDesc fun i => (restrictMod φ).map (Mod.sumι Y i)).toLinearMap := by
  let g := (Mod.sumDesc fun i => (restrictMod φ).map (Mod.sumι Y i)).toLinearMap
  have hg : ∀ x i, (g x).1 i = (x i).1 := fun x i => by
    induction x using DirectSum.induction_on with
    | zero => exact congrArg (fun z => z.1 i) (map_zero g)
    | of j m =>
      refine (congrArg (fun q => (q.toLinearMap m).1 i)
        (Mod.sumι_desc (fun i => (restrictMod φ).map (Mod.sumι Y i)) j)).trans ?_
      change DirectSum.of (fun i => (Y i).carrier) j m.1 i = _
      rcases eq_or_ne i j with rfl | h
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h]
        rfl
    | add x y hx hy =>
      refine (congrArg (fun z => z.1 i) (map_add g x y)).trans ?_
      exact congrArg₂ (· + ·) hx hy
  refine ⟨fun x y h => DFinsupp.ext fun i => Subtype.ext ?_, fun y =>
    ⟨DirectSum.lmap (fun i => toCut φ (Y i)) y.1, Subtype.ext (DFinsupp.ext fun i => ?_)⟩⟩
  · exact (hg x i).symm.trans ((congrArg (fun z => z.1 i) h).trans (hg y i))
  · exact (hg _ i).trans ((congrArg Subtype.val (DirectSum.lmap_apply _ y.1 i)).trans
      (congrArg (fun z : (Mod.sum Y).carrier => z i) y.2))

/-- The restriction of homotopy categories preserves direct sums. -/
instance preservesColimitsOfShape_restrictHomotopy (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (restrictHomotopy φ) := by
  have h : ∀ Y : ι → HomotopyCategory A,
      PreservesColimit (Discrete.functor Y) (restrictHomotopy φ) := fun Y => by
    let f := Mod.sumDesc fun i => (restrictMod φ).map (Mod.sumι (fun i => (Y i).as) i)
    let e := @asIso _ _ _ _ f
      (Mod.isIso_of_bijective f (bijective_restrict_sum φ fun i => (Y i).as))
    refine preservesColimit_of_preserves_colimit_cocone (isColimitSumCofan fun i => (Y i).as)
      ((isColimitMapCoconeCofanMkEquiv (restrictHomotopy φ) Y fun i =>
        (toHomotopy A).map (Mod.sumι (fun i => (Y i).as) i)).symm
        (IsColimit.ofIsoColimit (isColimitSumCofan fun i => (Y i).as.restrict φ)
          (Cofan.ext ((toHomotopy B).mapIso e) fun i => ?_)))
    exact ((toHomotopy B).map_comp _ _).symm.trans
      (congrArg (toHomotopy B).map (Mod.sumι_desc _ i))
  exact preservesColimitsOfShape_of_discrete _

end Sums

section Field

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The projection to the derived category preserves direct sums. -/
instance preservesColimitsOfShape_derivedQ (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (derivedQ A) := by
  have := isStableUnderCoproductsOfShape_quasiIso (A := A) ι
  have h : ∀ Y : ι → HomotopyCategory A, PreservesColimit (Discrete.functor Y) (derivedQ A) :=
    fun Y => preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct Y)
      ((isColimitMapCoconeCofanMkEquiv (derivedQ A) Y fun i => Sigma.ι Y i).symm
        (Localization.nonempty_isColimit_cofan (derivedQ A) (quasiIso A) Y).some)
  exact preservesColimitsOfShape_of_discrete _

/-- **The restriction of derived categories preserves direct sums.** -/
theorem preservesColimitsOfShape_restrictDerived (φ : AlgHom B A) (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι) (restrictDerived φ) := by
  have := Localization.essSurj (derivedQ A) (quasiIso A)
  exact preservesColimitsOfShape_of_iso (T := restrictHomotopy φ) (L₁ := derivedQ B)
    (L₂ := derivedQ A) (eqToIso (Localization.Construction.fac _ _)).symm

variable {φ : AlgHom B A} {F : DerivedCategory B ⥤ DerivedCategory A}

/-- **The induction preserves compact objects.** -/
theorem isCompact_of_isInduction (hF : IsInduction φ F) {X : DerivedCategory B}
    (hX : IsCompact.{u} X) : IsCompact.{u} (F.obj X) := by
  obtain ⟨adj⟩ := (isInduction_iff_adjunction φ F).1 hF
  have := hasCoproducts_derivedCategory (A := A)
  have := hasCoproducts_derivedCategory (A := B)
  have := preservesColimitsOfShape_restrictDerived φ
  exact hX.map_leftAdjoint adj

/-- The modules `A{r}` are orthogonal to the quasi-isomorphisms. -/
theorem leftOrthogonal_regular (A : Alg k p δ) (r : ℤ) :
    (quasiIso A).LeftOrthogonal ((toHomotopy A).obj ((Mod.regular A).shift r)) := by
  rintro M N _ ⟨s, hs, rfl⟩
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := (toHomotopy A).map_surjective (Y := M.as) a
    obtain ⟨b, rfl⟩ := (toHomotopy A).map_surjective (Y := M.as) b
    obtain ⟨y, hy, hyd, rfl⟩ := exists_ofCycle_eq a
    obtain ⟨z, hz, hzd, rfl⟩ := exists_ofCycle_eq b
    obtain ⟨g, hg, hgd, ⟨h', hh', hgs⟩, -⟩ := hs
    obtain ⟨H, hH, hHs⟩ := (functor_map_eq_iff (ofCycle y hy hyd ≫ s) (ofCycle z hz hzd ≫ s)).1
      (((toHomotopy A).map_comp _ _).trans (h.trans ((toHomotopy A).map_comp _ _).symm))
    have h₀ : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
    have h₁ : (1 : A.carrier) ∈ A.grading (r - r) := by
      rw [sub_self]
      exact A.isPDGAlgebra.graded.one_mem
    have h₂ : s.toLinearMap (y - z) = (N.as.d ^ (p - 1)) (H (1 : A.carrier)) := by
      refine Eq.trans ?_ ((hHs (1 : A.carrier)).trans
        (homotopySum_of_cycle (M := (Mod.regular A).shift r) (map_zero H) h₀))
      rw [map_sub]
      exact (congrArg₂ (fun a b => s.toLinearMap a - s.toLinearMap b) (one_smul A.carrier y)
        (one_smul A.carrier z)).symm
    have h₃ : g (s.toLinearMap (y - z)) - (y - z) = (M.as.d ^ (p - 1)) (h' (y - z)) :=
      (hgs _).trans (homotopySum_of_cycle (map_zero h') (by rw [map_sub, hyd, hzd, sub_self]))
    refine map_ofCycle_eq hz hzd hy hyd (w := g (H (1 : A.carrier)) - h' (y - z))
      (sub_mem (hg _ _ (hH r _ h₁)) (hh' r _ (sub_mem hy hz))) ?_
    rw [map_sub, ← h₃, h₂, Mod.map_d_pow hgd, sub_sub_cancel]
  · obtain ⟨b, rfl⟩ := (toHomotopy A).map_surjective (Y := N.as) b
    obtain ⟨y, hy, hyd, rfl⟩ := exists_ofCycle_eq b
    obtain ⟨x, hx, hxd, w, hw, h⟩ := exists_cycle hs hy hyd
    refine ⟨(toHomotopy A).map (ofCycle x hx hxd), ((toHomotopy A).map_comp _ s).symm.trans
      (Eq.trans (congrArg (toHomotopy A).map ?_) (map_ofCycle_eq hy hyd (s.map_mem r x hx)
        (by rw [← s.map_d, hxd, map_zero]) hw h))⟩
    exact Mod.hom_ext fun a => s.toLinearMap.map_smul a x

/-- For a unital morphism `φ : B → A` the module `A ⊗_B B{r}` is `A{r}`. -/
theorem nonempty_induce_regular_iso (h1 : φ.toNonUnitalAlgHom 1 = 1) (r : ℤ) :
    Nonempty (((Mod.regular B).shift r).induce φ ≅ (Mod.regular A).shift r) := by
  have h₀ : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  have h₁ : (1 : A.carrier) ∈ A.grading (r - r) := by
    rw [sub_self]
    exact A.isPDGAlgebra.graded.one_mem
  let e : (((Mod.regular A).shift r).restrict φ).carrier :=
    ⟨(1 : A.carrier), (congrArg (· * (1 : A.carrier)) h1).trans (one_mul 1)⟩
  let f : ((Mod.regular B).shift r).induce φ ⟶ (Mod.regular A).shift r :=
    AlgHom.indUncurry φ (ofCycle e h₁ (Subtype.ext h₀))
  let M := (Mod.regular B).shift r
  have hf₁ : ∀ (a : A.carrier) (b : B.carrier),
      f.toLinearMap (AlgHom.indTmul φ M a b) = a * φ.toNonUnitalAlgHom b := fun a b =>
    congrArg (a * ·) (mul_one (φ.toNonUnitalAlgHom b))
  let j : A.carrier →ₗ[A.carrier] (M.induce φ).carrier :=
    LinearMap.toSpanSingleton A.carrier _ (AlgHom.indTmul φ M 1 (1 : B.carrier))
  have hj : ∀ a : A.carrier, j a = AlgHom.indTmul φ M a (1 : B.carrier) := fun a =>
    (AlgHom.smul_indTmul φ M a 1 _).trans (by rw [mul_one])
  have hf : Function.Bijective f.toLinearMap := by
    refine Function.bijective_iff_has_inverse.2 ⟨j, LinearMap.congr_fun (f := j.comp f.toLinearMap)
      (g := LinearMap.id) (induce_ext φ fun a b => ?_), fun a => ?_⟩
    · refine (congrArg j (hf₁ a b)).trans ((hj _).trans ((AlgHom.mk_mul_tmul φ M a b _).trans ?_))
      exact congrArg (AlgHom.indTmul φ M a) (mul_one (show B.carrier from b))
    · refine (congrArg f.toLinearMap (hj a)).trans ((hf₁ a 1).trans ?_)
      rw [h1]
      exact mul_one (show A.carrier from a)
  have := Mod.isIso_of_bijective f hf
  exact ⟨asIso f⟩

/-- **The induction along `φ` gives a map `K₀(B) → K₀(A)`**, which takes `B{r}` to `A{r}` if `φ` is
unital. -/
theorem exists_grothendieckGroup_map (hF : IsInduction φ F) :
    ∃ f : GrothendieckGroup B →+ GrothendieckGroup A,
      (∀ X hX, f (GrothendieckGroup.of X hX) =
        GrothendieckGroup.of (F.obj X) (isCompact_of_isInduction hF hX)) ∧
      (φ.toNonUnitalAlgHom 1 = 1 → ∀ r, f (GrothendieckGroup.of _ (isCompact_regular r)) =
        GrothendieckGroup.of _ (isCompact_regular r)) := by
  obtain ⟨f, hf⟩ := GrothendieckGroup.exists_map F (fun _ => isCompact_of_isInduction hF)
    (exists_isExactTriple_of_isInduction hF)
  refine ⟨f, hf, fun h1 r => (hf _ _).trans ?_⟩
  obtain ⟨e⟩ := nonempty_iso_induce hF (isQuasiIso_id _) (leftOrthogonal_regular B r)
  obtain ⟨i⟩ := nonempty_induce_regular_iso h1 r
  exact GrothendieckGroup.of_eq_of_iso _ _
    (e ≪≫ (derivedQ A).mapIso ((toHomotopy A).mapIso i))

end Field

end Checks.PDGResolution
