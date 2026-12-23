/-
Chow's lemma for integral schemes, separated and of finite type over a ring.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.Construction
import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.ProjectiveSpace
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Chow's lemma

An integral scheme, separated and of finite type over a ring, is the image of an integral scheme
immersed in an iterated product of projective spaces (more generally, of proper schemes into which
affine schemes of finite type immerse), by a proper surjection that is an
isomorphism over a non-empty open. The products are kept abstract: any class of schemes over the
base that contains the projective spaces and is closed under fibre products will serve.
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace Chow

variable {S : Scheme.{u}}

/-- A non-empty finite family in a class of proper `S`-schemes closed under fibre products maps
compatibly from one member of the class that receives every compatible family of maps. -/
theorem exists_target (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ S) → Prop)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ S) (r : R ⟶ S),
      C q → C r → C (pullback.fst q r ≫ q))
    {ι : Type*} (P : ι → Scheme.{u}) (p : ∀ i, P i ⟶ S) (hp : ∀ i, C (p i))
    [∀ i, IsProper (p i)] (J : Finset ι) (hJ : J.Nonempty) :
    ∃ (Q : Scheme.{u}) (t : Q ⟶ S), C t ∧ IsProper t ∧ ∃ q : ∀ i ∈ J, Q ⟶ P i,
      (∀ i hi, q i hi ≫ p i = t) ∧
        ∀ (T : Scheme.{u}) (a : T ⟶ S) (f : ∀ i, T ⟶ P i), (∀ i, f i ≫ p i = a) →
          ∃ j : T ⟶ Q, j ≫ t = a ∧ ∀ i hi, j ≫ q i hi = f i := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton i =>
    refine ⟨P i, p i, hp i, inferInstance,
      fun k hk => eqToHom (congrArg P (Finset.mem_singleton.mp hk)).symm, fun k hk => ?_,
      fun T a f hf => ⟨f i, hf i, fun k hk => ?_⟩⟩
    · obtain rfl := Finset.mem_singleton.mp hk
      simp
    · obtain rfl := Finset.mem_singleton.mp hk
      simp
  | cons i J hi hJ ih =>
    obtain ⟨Q, t, hCt, ht, q, hqt, hlift⟩ := ih
    refine ⟨pullback (p i) t, pullback.fst (p i) t ≫ p i, hprod (p i) t (hp i) hCt, inferInstance,
      fun k hk => if h : k = i then pullback.fst (p i) t ≫ eqToHom (congrArg P h).symm
        else pullback.snd (p i) t ≫ q k ((Finset.mem_cons.mp hk).resolve_left h),
      fun k hk => ?_, fun T a f hf => ?_⟩
    · by_cases h : k = i
      · subst h
        simp
      · simp only [dif_neg h, Category.assoc, hqt, pullback.condition]
    · obtain ⟨j, hjt, hjq⟩ := hlift T a f hf
      refine ⟨pullback.lift (f i) j (by rw [hf, hjt]), ?_, fun k hk => ?_⟩
      · rw [pullback.lift_fst_assoc, hf]
      · by_cases h : k = i
        · subst h
          simp only [dite_true, eqToHom_refl, Category.comp_id]
          exact pullback.lift_fst _ _ _
        · simp only [dif_neg h, pullback.lift_snd_assoc, hjq]

end Chow

/-- **Chow's lemma for a class of targets.** Let `Z` be integral, separated and of finite type over
a ring `A`, and let `C` be a class of `A`-schemes, closed under fibre products, into a proper
member of which every affine `A`-scheme of finite type immerses. Then there are an integral scheme `Z'`, a proper surjection `π : Z' ⟶ Z` that is an
isomorphism over a non-empty open `U`, and an immersion of `Z'` over `A` into a proper member of
`C`, quasi-compact, and closed when `Z` is proper over `A`. -/
theorem exists_chow_of_exists_isImmersion {A : Type u} [CommRing A] {Z : Scheme.{u}} (s : Z ⟶ Spec (.of A))
    [IsIntegral Z] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop)
    (himm : ∀ ⦃Y : Scheme.{u}⦄ [IsAffine Y] (y : Y ⟶ Spec (.of A)) [LocallyOfFiniteType y],
      ∃ (P : Scheme.{u}) (p : P ⟶ Spec (.of A)) (g : Y ⟶ P),
        C p ∧ IsProper p ∧ IsImmersion g ∧ g ≫ p = y)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of A)) (r : R ⟶ Spec (.of A)),
      C q → C r → C (pullback.fst q r ≫ q)) :
    ∃ (Q : Scheme.{u}) (t : Q ⟶ Spec (.of A)) (Z' : Scheme.{u}) (π : Z' ⟶ Z) (h : Z' ⟶ Q)
      (U : Z.Opens), C t ∧ IsProper t ∧ Nonempty U.toScheme ∧ IsIntegral Z' ∧ IsProper π ∧
        Surjective π ∧ IsIso (π ∣_ U) ∧ π ≫ s = h ≫ t ∧ IsImmersion h ∧ QuasiCompact h ∧
          (IsProper s → IsClosedImmersion h) := by
  classical
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace s
  obtain ⟨F₀, hF₀⟩ := isCompact_univ.elim_finite_subcover
    (fun V : Z.affineOpens => ((V : Z.Opens) : Set Z)) (fun V => V.1.isOpen) (by
      intro x _
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
        Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
  let F := F₀.filter fun V : Z.affineOpens => genericPoint Z ∈ (V : Z.Opens)
  have hgen {x : Z} {V : Z.affineOpens} (hx : x ∈ (V : Z.Opens)) :
      genericPoint Z ∈ (V : Z.Opens) :=
    ((genericPoint_spec Z).mem_open_set_iff V.1.isOpen).mpr ⟨x, Set.mem_univ _, hx⟩
  have hF : ∀ x : Z, ∃ V ∈ F, x ∈ (V : Z.Opens) := fun x => by
    obtain ⟨V, hVF, hxV⟩ := Set.mem_iUnion₂.mp (hF₀ (Set.mem_univ x))
    exact ⟨V, Finset.mem_filter.mpr ⟨hVF, hgen hxV⟩, hxV⟩
  obtain ⟨_, ⟨(U : Z.Opens), hU, rfl⟩, hηU, hUF⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show genericPoint Z ∈ ⋂ V ∈ F, ((V : Z.Opens) : Set Z) from
      Set.mem_iInter₂.mpr fun V hV => (Finset.mem_filter.mp hV).2)
    (isOpen_biInter_finset fun V _ => V.1.isOpen)
  have hle (V : F) : U ≤ (V.1 : Z.Opens) := fun x hx => Set.mem_iInter₂.mp (hUF hx) V.1 V.2
  have (V : F) : IsAffine (V.1 : Z.Opens).toScheme := V.1.2
  choose P p g hCp hp hg hgs using fun V : F => himm ((V.1 : Z.Opens).ι ≫ s)
  have hne : (Finset.univ : Finset F).Nonempty := by
    obtain ⟨V, hV, -⟩ := hF (genericPoint Z)
    exact ⟨⟨V, hV⟩, Finset.mem_univ _⟩
  obtain ⟨Q, t, hCt, ht, q, hqt, hlift⟩ :=
    Chow.exists_target C hprod P p hCp Finset.univ hne
  obtain ⟨j, hjt, hjq⟩ := hlift U.toScheme (U.ι ≫ s) (fun V => Z.homOfLE (hle V) ≫ g V)
    fun V => by rw [Category.assoc, hgs, Scheme.homOfLE_ι_assoc]
  have : Nonempty U.toScheme := ⟨⟨_, hηU⟩⟩
  have : IsAffine U.toScheme := hU
  have : QuasiCompact (U.ι ≫ s) := inferInstance
  have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι s
  have hcover : ⨆ V : F, (V.1 : Z.Opens) = ⊤ := eq_top_iff.mpr fun x _ => by
    obtain ⟨V, hV, hx⟩ := hF x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hx⟩
  obtain ⟨Z', π, h, hint, hπ, hcomp, himm, hiso, hclosed⟩ := Chow.exists_proper_isImmersion s t
    (fun V : F => (V.1 : Z.Opens)) hcover P p g hgs
    (fun V => q V (Finset.mem_univ V)) (fun V => hqt V _) U hle j hjt (fun V => hjq V _)
  have : IsDominant π := by
    refine ⟨Dense.mono ?_ (U.isOpen.dense ⟨_, hηU⟩)⟩
    intro x hx
    obtain ⟨y, hy⟩ := (π ∣_ U).surjective ⟨x, hx⟩
    exact ⟨y.1, (morphismRestrict_base_coe π U y).symm.trans (congrArg Subtype.val hy)⟩
  have : QuasiCompact (h ≫ t) := hcomp ▸ inferInstance
  exact ⟨Q, t, Z', π, h, U, hCt, ht, ‹_›, hint, hπ, inferInstance, hiso, hcomp, himm,
    QuasiCompact.of_comp h t, hclosed⟩

/-- **Chow's lemma.** Let `Z` be integral, separated and of finite type over a ring `A`, and let
`C` be a class of `A`-schemes that contains the projective spaces and is closed under fibre
products. Then there are an integral scheme `Z'`, a proper surjection `π : Z' ⟶ Z` that is an
isomorphism over a non-empty open `U`, and an immersion of `Z'` over `A` into a proper member of
`C`, quasi-compact, and closed when `Z` is proper over `A`. -/
theorem exists_chow {A : Type u} [CommRing A] {Z : Scheme.{u}} (s : Z ⟶ Spec (.of A))
    [IsIntegral Z] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop)
    (hproj : ∀ n, C (projectiveSpaceToBase n A))
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of A)) (r : R ⟶ Spec (.of A)),
      C q → C r → C (pullback.fst q r ≫ q)) :
    ∃ (Q : Scheme.{u}) (t : Q ⟶ Spec (.of A)) (Z' : Scheme.{u}) (π : Z' ⟶ Z) (h : Z' ⟶ Q)
      (U : Z.Opens), C t ∧ IsProper t ∧ Nonempty U.toScheme ∧ IsIntegral Z' ∧ IsProper π ∧
        Surjective π ∧ IsIso (π ∣_ U) ∧ π ≫ s = h ≫ t ∧ IsImmersion h ∧ QuasiCompact h ∧
          (IsProper s → IsClosedImmersion h) :=
  exists_chow_of_exists_isImmersion s C (fun _ _ y _ => by
    obtain ⟨n, g, hg, hgy⟩ := exists_isImmersion_projectiveSpace y
    exact ⟨_, _, g, hproj n, inferInstance, hg, hgy⟩) hprod

end AlgebraicGeometry
