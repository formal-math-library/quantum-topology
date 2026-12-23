import Canon.AlgebraicTopology.Chromatic.OrientedDeformation
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace AddCommGrpCat

open CategoryTheory Limits

/-- Degenerate: the trivial group is a finite abelian `p`-group (of order `p⁰`).
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
theorem isFinitePGroup_of_subsingleton (p : ℕ) (M : AddCommGrpCat.{0}) [Subsingleton M] :
    IsFinitePGroup p M :=
  ⟨Finite.of_subsingleton, 0, by rw [Nat.card_of_subsingleton (0 : M), pow_zero]⟩

/-- `ℤ/p^k` is a finite abelian `p`-group.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
theorem isFinitePGroup_zmod_pow (p k : ℕ) [Fact p.Prime] :
    IsFinitePGroup p (AddCommGrpCat.of (ZMod (p ^ k))) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ⟨inferInstanceAs (Finite (ZMod (p ^ k))), k, Nat.card_zmod _⟩

/-- Non-instance: `ℤ/6` is not a finite abelian `2`-group.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
theorem not_isFinitePGroup_zmod_six : ¬ IsFinitePGroup 2 (AddCommGrpCat.of (ZMod 6)) := by
  rintro ⟨-, k, hk⟩
  have hk' : (6 : ℕ) = 2 ^ k := (Nat.card_zmod 6).symm.trans hk
  have h3 : 3 ∣ 2 ^ k := hk' ▸ (by norm_num : 3 ∣ 6)
  exact absurd (Nat.le_of_dvd (by norm_num) (Nat.prime_three.dvd_of_dvd_pow h3)) (by norm_num)

/-- Degenerate: the Pontryagin dual of the trivial group is trivial.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
theorem subsingleton_pontryaginDual_obj (M : AddCommGrpCat.{0}) [Subsingleton M] :
    Subsingleton (pontryaginDual.obj (Opposite.op M)) :=
  ⟨fun f g ↦ (AddCommGrpCat.isZero_of_subsingleton M).eq_of_src
    (f : M ⟶ AddCommGrpCat.of (AddCircle (1 : ℚ))) g⟩

/-- Agreement with Mathlib: `M^*` is `CharacterModule M = Hom(M, AddCircle (1 : ℚ))`, naturally in
`M`: on `f : M → N` the dual map is `CharacterModule.dual f`.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
theorem exists_addEquiv_characterModule :
    ∃ e : ∀ M : AddCommGrpCat.{0}, pontryaginDual.obj (Opposite.op M) ≃+ CharacterModule M,
      ∀ {M N : AddCommGrpCat.{0}} (f : M ⟶ N) (χ : pontryaginDual.obj (Opposite.op N)),
        e M (pontryaginDual.map f.op χ) = CharacterModule.dual f.hom.toIntLinearMap (e N χ) :=
  ⟨fun M ↦ AddCommGrpCat.homAddEquiv (M := M) (N := AddCommGrpCat.of (AddCircle (1 : ℚ))),
    fun _ _ ↦ rfl⟩

/-- Test (`(ℤ/n)^* ≅ ℤ/n`, at `n = 2`): the dual of `ℤ/2` has exactly two elements, `0` and the
character `1 ↦ 1/2 mod ℤ`.
Catalogue: ht-not-pontryagin-dual-of-a-finite-abelian-p-group. -/
theorem natCard_pontryaginDual_zmod_two :
    Nat.card (pontryaginDual.obj (Opposite.op (AddCommGrpCat.of (ZMod 2)))) = 2 := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  let e₁ : pontryaginDual.obj (Opposite.op (AddCommGrpCat.of (ZMod 2))) ≃
      {u : AddCircle (1 : ℚ) // (2 : ℕ) • u = 0} :=
    (AddCommGrpCat.homAddEquiv (M := AddCommGrpCat.of (ZMod 2))
      (N := AddCommGrpCat.of (AddCircle (1 : ℚ)))).toEquiv.trans <|
      (ZMod.lift 2).symm.trans <| (zmultiplesHom _).symm.subtypeEquiv fun f ↦ by
        rw [zmultiplesHom_symm_apply, ← map_nsmul, nsmul_one]
  have hne : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    have h : ((2 * k : ℤ) : ℚ) = 1 := by rw [Int.cast_mul, hk]; norm_num
    have : 2 * k = 1 := by exact_mod_cast h
    omega
  let e₂ : Fin 2 ≃ {u : AddCircle (1 : ℚ) // (2 : ℕ) • u = 0} := by
    refine Equiv.ofBijective (fun m ↦ ⟨((m.val : ℚ) / 2 * 1 : ℚ),
      (AddCircle.nsmul_eq_zero_iff (by norm_num)).2 ⟨m.val, m.2, rfl⟩⟩) ⟨?_, ?_⟩
    · intro a b hab
      have hab : (((a.val : ℚ) / 2 * 1 : ℚ) : AddCircle (1 : ℚ)) = (((b.val : ℚ) / 2 * 1 : ℚ)) :=
        congrArg Subtype.val hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (by simpa using hab.symm) hne
      · exact absurd (by simpa using hab) hne
      · rfl
    · rintro ⟨u, hu⟩
      obtain ⟨m, hm, rfl⟩ := (AddCircle.nsmul_eq_zero_iff (by norm_num)).1 hu
      exact ⟨⟨m, hm⟩, rfl⟩
  rw [Nat.card_congr (e₁.trans e₂.symm), Nat.card_eq_fintype_card, Fintype.card_fin]

end AddCommGrpCat

namespace AlgebraicGeometry.Spectral

universe w

open CategoryTheory Simplicial

section ClassifyingSpaces

open ComplementaryLemmas ComplementaryLemmas.EilenbergMacLane EilenbergMacLaneSpaces

/-- `BM` is the space of the complex with `M` in degree `-1`.
Catalogue: ht-con-quillen-p-divisible-group. -/
theorem ClassifyingSpaces.toMap_app (M : AddCommGrpCat.{0}) :
    ClassifyingSpaces.toMap.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ M) =
      CoherentNerve.vertexOf (spaceKan (shifted M 1)) :=
  congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{0}).app _) (nerveMap_app_mk₀ _ _)

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- The equivalence of `BM` with `K(M, 1)`.
Catalogue: ht-con-quillen-p-divisible-group. -/
noncomputable def ClassifyingSpaces.iso (M : AddCommGrpCat.{0}) :
    SSet.hoObj (ClassifyingSpaces.toMap.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ M)) ≅
      SSet.hoObj (em M 1) :=
  eqToIso (congrArg SSet.hoObj (ClassifyingSpaces.toMap_app M)) ≪≫ (shiftedIso M 1).symm

/-- On a homomorphism `f : M → N` the functor `B` is `K(f, 1)`.
Catalogue: ht-con-quillen-p-divisible-group. -/
theorem ClassifyingSpaces.iso_hom_naturality {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    SSet.Truncated.HomotopyCategory.homMk
        ((nerve.edgeMk f).map ClassifyingSpaces.toMap).toTruncated ≫
        (ClassifyingSpaces.iso N).hom =
      (ClassifyingSpaces.iso M).hom ≫
        omegaInfinityMap ((DerivedCategory.singleFunctor AddCommGrpCat.{0} _).map f) := by
  have h := homotopyHom_comp_eqToHom (ClassifyingSpaces.toMap_app M)
    (ClassifyingSpaces.toMap_app N) ((nerve.edgeMk f).map ClassifyingSpaces.toMap)
    (InfinityCat.SpacesProduct.edgeOfHom (kanFunctor.map (shiftedMap f 1)))
    (congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{0}).app _) (nerveMap_app_mk₁ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (shiftedIso N 1).inv) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (shiftedIso_inv_comp_omegaHom f 1).symm

end ClassifyingSpaces

section Quillen

open EilenbergMacLaneSpaces

/-- The vertex `M` of `N(Ab^p_fin)`, as a vertex of `N((Ab^p_fin)^op)^op`. -/
abbrev finitePGroupVertex {p : ℕ} (M : AddCommGrpCat.FinitePGroup p) :
    (SSet.op (nerve (AddCommGrpCat.FinitePGroup p)ᵒᵖ)) _⦋0⦌ :=
  SSet.opObjEquiv.symm
    (ComposableArrows.mk₀ (Opposite.op M) : (nerve (AddCommGrpCat.FinitePGroup p)ᵒᵖ) _⦋0⦌)

/-- The edge `g : M → M'` of `N(Ab^p_fin)`, as an edge of `N((Ab^p_fin)^op)^op`. -/
abbrev finitePGroupEdge {p : ℕ} {M M' : AddCommGrpCat.FinitePGroup p} (g : M ⟶ M') :
    (SSet.op (nerve (AddCommGrpCat.FinitePGroup p)ᵒᵖ)) _⦋1⦌ :=
  SSet.opObjEquiv.symm
    (ComposableArrows.mk₁ g.op : (nerve (AddCommGrpCat.FinitePGroup p)ᵒᵖ) _⦋1⦌)

variable {C : AlgebrasOver.{0}} [HasDerivedCategory.{w} AddCommGrpCat.{0}] (p : ℕ)
  (Ch : CochainAlgebras C)

/-- The algebra at `M` is `C*(X; A)` for a space `X ≃ K(M^*, 1)`, the classifying space of the
Pontryagin dual `M^*` (not of `M`).
Catalogue: ht-con-quillen-p-divisible-group. -/
theorem quillenPDivisibleGroup_app (M : AddCommGrpCat.FinitePGroup p) :
    ∃ X : C.spaces _⦋0⦌, (quillenPDivisibleGroup p Ch).app _ (finitePGroupVertex M) =
        Ch.cochainsObj X ∧
      Nonempty (SSet.hoObj X ≅
        SSet.hoObj (em (AddCommGrpCat.pontryaginDual.obj (Opposite.op M.obj)) 1)) := by
  refine ⟨_, ?_, ⟨ClassifyingSpaces.iso (AddCommGrpCat.pontryaginDual.obj (Opposite.op M.obj))⟩⟩
  change Ch.cochains.app _ (SSet.opObjEquiv.symm (ClassifyingSpaces.toMap.app _ ((nerveMap
    ((ObjectProperty.ι _).op ⋙ AddCommGrpCat.pontryaginDual)).app (Opposite.op ⦋0⦌)
      (ComposableArrows.mk₀ (Opposite.op M))))) = _
  rw [nerveMap_app_mk₀]
  rfl

/-- At the trivial group the algebra is `C*(X; A)` with `X ≃ K(T, 1)`, `T` trivial.
Catalogue: ht-con-quillen-p-divisible-group. -/
theorem quillenPDivisibleGroup_app_of_subsingleton (M : AddCommGrpCat.FinitePGroup p)
    [Subsingleton M.obj] :
    ∃ (X : C.spaces _⦋0⦌) (T : AddCommGrpCat.{0}), Subsingleton T ∧
      (quillenPDivisibleGroup p Ch).app _ (finitePGroupVertex M) =
        Ch.cochainsObj X ∧
      Nonempty (SSet.hoObj X ≅ SSet.hoObj (em T 1)) := by
  obtain ⟨X, h, e⟩ := quillenPDivisibleGroup_app p Ch M
  exact ⟨X, _, AddCommGrpCat.subsingleton_pontryaginDual_obj M.obj, h, e⟩

/-- On `g : M → M'` in `Ab^p_fin` the map of algebras is `C*(e; A)` for an edge
`e : B M'^* → B M^*` that is `K(g^*, 1)` up to `B M^* ≃ K(M^*, 1)`.
Catalogue: ht-con-quillen-p-divisible-group. -/
theorem quillenPDivisibleGroup_map {M M' : AddCommGrpCat.FinitePGroup p} (g : M ⟶ M') :
    ∃ e : SSet.Edge (ClassifyingSpaces.toMap.app _
        (ComposableArrows.mk₀ (AddCommGrpCat.pontryaginDual.obj (Opposite.op M'.obj))))
      (ClassifyingSpaces.toMap.app _
        (ComposableArrows.mk₀ (AddCommGrpCat.pontryaginDual.obj (Opposite.op M.obj)))),
      (quillenPDivisibleGroup p Ch).app _ (finitePGroupEdge g) =
        Ch.cochains.app _ (SSet.opObjEquiv.symm e.edge) ∧
      SSet.Truncated.HomotopyCategory.homMk e.toTruncated ≫ (ClassifyingSpaces.iso _).hom =
        (ClassifyingSpaces.iso _).hom ≫
          omegaInfinityMap ((DerivedCategory.singleFunctor AddCommGrpCat.{0} _).map
            (AddCommGrpCat.pontryaginDual.map g.hom.op)) := by
  refine ⟨(nerve.edgeMk (AddCommGrpCat.pontryaginDual.map g.hom.op)).map
    ClassifyingSpaces.toMap, ?_, ClassifyingSpaces.iso_hom_naturality _⟩
  change Ch.cochains.app _ (SSet.opObjEquiv.symm (ClassifyingSpaces.toMap.app _ ((nerveMap
    ((ObjectProperty.ι _).op ⋙ AddCommGrpCat.pontryaginDual)).app (Opposite.op ⦋1⦌)
      (ComposableArrows.mk₁ g.op)))) = _
  rw [nerveMap_app_mk₁]
  rfl

end Quillen

end AlgebraicGeometry.Spectral

namespace FormalGroup

universe u

open CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {U : UniversalFGL.{u}} {W : U.UniversalIso}
  {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) (ComplexShape.down ℤ)}
  {ρ : UniversalFGL.Coaction W H} {D : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
  {L : LubinTateFunctor D} {hD : ∀ X : FG.{u} p n, (D X).toDef.G.IsLandweberExact}
  {LE : ∀ X : FG.{u} p n, UniversalFGL.LandweberEquivalence ρ (D X).E}
  (E : MoravaETheory U ρ L hD LE) (X : FG.{u} p n)

/-- Equivariance: for `e : X ≅ Y` in `FG`, `e⁻¹γe ∈ Aut Y` acts on `E(Y)` as `γ` acts on `E(X)`,
conjugated by `E(e⁻¹) : E(X) ≅ E(Y)`.
Catalogue: ht-def-morava-stabilizer-group-2. -/
theorem stabilizerAction_conjAut {Y : FG.{u} p n} (e : X ≅ Y) (γ : Aut X) :
    E.stabilizerAction Y (e.conjAut γ) =
      (E.toFunctor.mapIso e.symm.op).conjAut (E.stabilizerAction X γ) := by
  ext
  change E.toFunctor.map (e.conjAut γ).inv.op = _
  rw [Iso.conjAut_hom, Iso.conj_apply, Iso.conjAut_apply]
  change E.toFunctor.map ((e.inv ≫ γ.inv) ≫ e.hom).op =
    E.toFunctor.map e.hom.op ≫ E.toFunctor.map γ.inv.op ≫ E.toFunctor.map e.inv.op
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]

/-- The action of `γ` is inverse to `E(γ)`.
Catalogue: ht-def-morava-stabilizer-group-2. -/
theorem stabilizerAction_hom_comp_map (γ : Aut X) :
    (E.stabilizerAction X γ).hom ≫ E.toFunctor.map γ.hom.op = 𝟙 _ := by
  change E.toFunctor.map γ.inv.op ≫ _ = _
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, γ.hom_inv_id, op_id,
    CategoryTheory.Functor.map_id]

end FormalGroup
