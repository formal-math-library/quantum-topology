import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.FlasqueDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Derived direct image from an open set by flasque complexes

On a space with a sheaf of rings the derived direct image from an open `D`, a right adjoint of
restriction on derived categories, takes the restriction of a bounded below complex `K` of flasque
modules to the extension `j_* j^* K`. For two opens these extensions form a Mayer–Vietoris
triangle, so their properties that are stable under triangles are checked on the members of a
family of opens stable under intersection.

## Main results

* `CategoryTheory.Adjunction.nonempty_obj_Q_iso_of_isKInjective`
* `ClassicalLanglands.nonempty_obj_restrict_iso_extendFromOpen`
* `ClassicalLanglands.prop_extendFromOpen_finset_sup`
-/

universe w w' v v' u u'

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Pretriangulated

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  {R : DerivedCategory D ⥤ DerivedCategory C}

/-- Any right adjoint of an exact functor on derived categories takes a K-injective complex to
the complex of its images. -/
theorem nonempty_obj_Q_iso_of_isKInjective (adj : F ⊣ G) (adj' : F.mapDerivedCategory ⊣ R)
    (L : CochainComplex D ℤ) [L.IsKInjective] :
    Nonempty (R.obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj L)) := by
  let a := adj'.homEquiv _ _ (derivedCounitAt adj L)
  have : IsIso a := by
    rw [isIso_iff_yoneda_map_bijective]
    intro T
    have e : (fun x : T ⟶ _ => x ≫ a) = adj'.homEquiv T _ ∘ fun x : T ⟶ _ =>
        F.mapDerivedCategory.map x ≫ derivedCounitAt adj L :=
      funext fun x => (adj'.homEquiv_naturality_left x _).symm
    rw [e]
    exact (adj'.homEquiv T _).bijective.comp (bijective_map_comp_derivedCounitAt adj L T)
  exact ⟨(asIso a).symm⟩

/-- Any right adjoint of an exact functor on derived categories takes the complex of the images of a
bounded below complex, if these are acyclic, to the complex of their images. -/
theorem nonempty_obj_iso_of_isAcyclicClass [EnoughInjectives D] [PreservesFiniteLimits G]
    (adj : F ⊣ G) (adj' : F.mapDerivedCategory ⊣ R) {P : ObjectProperty D}
    (hP : G.IsAcyclicClass P) (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hK : ∀ n, P (F.obj (K.X n))) :
    Nonempty (R.obj (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj K))) := by
  obtain ⟨I, i, _, hinj, hI⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  have : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map i) :=
    hP.quasiIso_map i a a hK fun n => hP.of_injective _
  obtain ⟨e⟩ := adj.nonempty_obj_Q_iso_of_isKInjective adj' I
  exact ⟨R.mapIso (F.mapDerivedCategoryFactors.app K ≪≫ asIso (DerivedCategory.Q.map i)) ≪≫ e ≪≫
    (asIso (DerivedCategory.Q.map ((G.mapHomologicalComplex _).map i))).symm⟩

end CategoryTheory.Adjunction

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Restriction to an open preserves flasque modules. -/
theorem IsFlasqueModule.restrictModules {M : SheafOfModules.{u} R} (hM : IsFlasqueModule M)
    (D : Opens X) : IsFlasqueModule ((restrictModules D R).obj M) :=
  fun _ _ h => hM (D.isOpenEmbedding.isOpenMap.functor.map (homOfLE h)).le

instance (D : Opens X) : PreservesFiniteLimits (directImageModules D R) :=
  have : PreservesLimitsOfSize.{0, 0} (directImageModules D R) :=
    (restrictModulesAdjunction D R).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

section Restrict

variable (D : Opens X) [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]
  {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
    DerivedCategory (SheafOfModules.{u} R)}

/-- The derived direct image from `D` takes the restriction of a bounded below complex of flasque
modules to the termwise extension from `D`. -/
theorem nonempty_obj_restrict_iso_extendFromOpen
    (adj : (restrictModules D R).mapDerivedCategory ⊣ J)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hK : ∀ n, IsFlasqueModule (K.X n)) :
    Nonempty (J.obj ((restrictModules D R).mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj (((extendFromOpen D R).mapHomologicalComplex _).obj K)) := by
  have := SheafOfModules.isGrothendieckAbelian (restrictSheafRing D R)
  obtain ⟨e⟩ := (restrictModulesAdjunction D R).nonempty_obj_iso_of_isAcyclicClass adj
    (isAcyclicClass_pushforward (directImageRingMap D R)) K a fun n => (hK n).restrictModules D
  refine ⟨e ≪≫ DerivedCategory.Q.mapIso ?_⟩
  exact HomologicalComplex.Hom.isoOfComponents
    (fun n => (restrictDirectImageIso D R).app (K.X n))
    fun m n _ => ((restrictDirectImageIso D R).hom.naturality (K.d m n)).symm

end Restrict

/-- The sections of the extension from the empty set vanish. -/
theorem isZero_extendFromOpen_bot (M : SheafOfModules.{u} R) :
    IsZero ((extendFromOpen (⊥ : Opens X) R).obj M) := by
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun (x : M.val.obj (op (⊥ ⊓ W.unop))) => ?_)
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨M.val.presheaf, M.isSheaf⟩ (fun i : PEmpty.{1} => i.elim) _
    (fun i => i.elim) (fun y (hy : y ∈ (⊥ : Opens X) ⊓ W.unop) => absurd hy.1 id) _ _ fun i => i.elim

section MayerVietoris

variable (A B : Opens X) (K : CochainComplex (SheafOfModules.{u} R) ℤ)

/-- The extension from an open, of a complex. -/
abbrev extendComplex : CochainComplex (SheafOfModules.{u} R) ℤ :=
  ((extendFromOpen A R).mapHomologicalComplex _).obj K

/-- The map between extensions of a complex for `B ≤ A`. -/
abbrev extendComplexMap {A B : Opens X} (h : B ≤ A) : extendComplex A K ⟶ extendComplex B K :=
  (NatTrans.mapHomologicalComplex (extendFromOpenMap R h) _).app K

/-- The Mayer–Vietoris sequence of extensions of a complex from two opens. -/
def mayerVietoris : ShortComplex (CochainComplex (SheafOfModules.{u} R) ℤ) :=
  ShortComplex.mk
    (biprod.lift (extendComplexMap K (le_sup_left : A ≤ A ⊔ B))
      (extendComplexMap K (le_sup_right : B ≤ A ⊔ B)))
    (biprod.desc (extendComplexMap K (inf_le_left : A ⊓ B ≤ A))
      (-extendComplexMap K (inf_le_right : A ⊓ B ≤ B)))
    (by
      rw [biprod.lift_desc, Preadditive.comp_neg, add_neg_eq_zero]
      ext n : 1
      exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
        ModuleCat.hom_ext <| LinearMap.ext fun (x : (K.X n).val.obj (op ((A ⊔ B) ⊓ W.unop))) =>
          (resHom_resHom (K.X n) _ _ x).trans (resHom_resHom (K.X n) _ _ x).symm)

variable {A B K}

/-- For flasque modules the Mayer–Vietoris sequence is short exact. -/
theorem shortExact_mayerVietoris (hK : ∀ n, IsFlasqueModule (K.X n)) :
    (mayerVietoris A B K).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  let M := K.X n
  let Y₁ := extendComplex A K
  let Y₂ := extendComplex B K
  let ι₁ := (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).f n
  let ι₂ := (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).f n
  let π₁ := (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁).f n
  let π₂ := (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂).f n
  let f := (mayerVietoris A B K).f.f n
  let g := (mayerVietoris A B K).g.f n
  let a₁ : _ ⟶ Y₁.X n := (extendFromOpenMap R (le_sup_left : A ≤ A ⊔ B)).app M
  let a₂ : _ ⟶ Y₂.X n := (extendFromOpenMap R (le_sup_right : B ≤ A ⊔ B)).app M
  let b₁ : Y₁.X n ⟶ _ := (extendFromOpenMap R (inf_le_left : A ⊓ B ≤ A)).app M
  let b₂ : Y₂.X n ⟶ _ := (extendFromOpenMap R (inf_le_right : A ⊓ B ≤ B)).app M
  have hf₁ : f ≫ π₁ = a₁ :=
    (HomologicalComplex.comp_f _ _ n).symm.trans (HomologicalComplex.congr_hom (biprod.lift_fst _ _) n)
  have hf₂ : f ≫ π₂ = a₂ :=
    (HomologicalComplex.comp_f _ _ n).symm.trans (HomologicalComplex.congr_hom (biprod.lift_snd _ _) n)
  have hg₁ : ι₁ ≫ g = b₁ :=
    (HomologicalComplex.comp_f _ _ n).symm.trans (HomologicalComplex.congr_hom (biprod.inl_desc _ _) n)
  have hg₂ : ι₂ ≫ g = -b₂ :=
    (HomologicalComplex.comp_f _ _ n).symm.trans (HomologicalComplex.congr_hom (biprod.inr_desc _ _) n)
  have htot : π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 _ :=
    HomologicalComplex.congr_hom (biprod.total (X := Y₁) (Y := Y₂)) n
  have hmono : Mono f := by
    refine Preadditive.mono_of_cancel_zero _ fun {N} φ hφ => ?_
    refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext <| LinearMap.ext fun y => ?_
    let s : M.val.obj (op ((A ⊔ B) ⊓ W.unop)) := φ.val.app W y
    have h0 : ∀ {P : SheafOfModules.{u} R} (π : _ ⟶ P),
        (f ≫ π).val.app W (φ.val.app W y) = 0 := fun π => by
      have h1 : φ ≫ f ≫ π = 0 := by rw [← Category.assoc, hφ, zero_comp]
      exact congr(($h1).val.app W y)
    have h₁ : resHom M (inf_le_inf_right W.unop le_sup_left : A ⊓ W.unop ≤ _) s = 0 :=
      (congr(($hf₁).val.app W s)).symm.trans (h0 π₁)
    have h₂ : resHom M (inf_le_inf_right W.unop le_sup_right : B ⊓ W.unop ≤ _) s = 0 :=
      (congr(($hf₂).val.app W s)).symm.trans (h0 π₂)
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.val.presheaf, M.isSheaf⟩
      (fun i : Bool => (bif i then A else B) ⊓ W.unop) ((A ⊔ B) ⊓ W.unop)
      (fun i => homOfLE (inf_le_inf_right _ (by cases i <;> simp)))
      (fun x hx => ?_) s 0 fun i => ?_
    · rcases hx.1 with h | h
      · exact Opens.mem_iSup.2 ⟨true, h, hx.2⟩
      · exact Opens.mem_iSup.2 ⟨false, h, hx.2⟩
    · rw [map_zero]
      cases i
      · exact h₂
      · exact h₁
  have hepi : ∀ (W : Opens X) (z : M.val.obj (op ((A ⊓ B) ⊓ W))),
      ∃ t, g.val.app (op W) t = z := fun W z => by
    obtain ⟨y, hy⟩ := hK n (inf_le_inf_right W inf_le_left : (A ⊓ B) ⊓ W ≤ A ⊓ W) z
    exact ⟨ι₁.val.app (op W) y, (congr(($hg₁).val.app (op W) y)).trans hy⟩
  have hepi' : Epi g := by
    refine (SheafOfModules.toSheaf R).epi_of_epi_map ?_
    refine (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
      ((SheafOfModules.toSheaf R).map g)).1 ?_
    refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun U s x hx => ?_
    obtain ⟨t, ht⟩ := hepi U s
    exact ⟨U, le_rfl, ⟨t, ht.trans (resHom_self ((extendComplex (A ⊓ B) K).X n) le_rfl s).symm⟩, hx⟩
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi'
  refine exact_of_locally_exact _ fun W s hs x hx => ⟨W, le_rfl, hx, ?_⟩
  let p : M.val.obj (op (A ⊓ W)) := π₁.val.app (op W) s
  let q : M.val.obj (op (B ⊓ W)) := π₂.val.app (op W) s
  have hs' : ι₁.val.app (op W) p + ι₂.val.app (op W) q = s :=
    congr(($htot).val.app (op W) s)
  have heq : resHom M (inf_le_inf_right W inf_le_left : (A ⊓ B) ⊓ W ≤ A ⊓ W) p =
      resHom M (inf_le_inf_right W inf_le_right : (A ⊓ B) ⊓ W ≤ B ⊓ W) q := by
    have h : g.val.app (op W) (ι₁.val.app (op W) p + ι₂.val.app (op W) q) = 0 :=
      (congrArg _ hs').trans hs
    refine add_neg_eq_zero.1 (Eq.trans ?_ ((map_add (g.val.app (op W)).hom _ _).symm.trans h))
    exact congrArg₂ (· + ·) (congr(($hg₁).val.app (op W) p)).symm
      (congr(($hg₂).val.app (op W) q)).symm
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.val.presheaf, M.isSheaf⟩
    (fun i : Bool => (bif i then A else B) ⊓ W) ((A ⊔ B) ⊓ W)
    (fun i => homOfLE (inf_le_inf_right _ (by cases i <;> simp)))
    (fun x hx => by
      rcases hx.1 with h | h
      · exact Opens.mem_iSup.2 ⟨true, h, hx.2⟩
      · exact Opens.mem_iSup.2 ⟨false, h, hx.2⟩)
    (fun i => match i with
      | true => p
      | false => q)
    (fun i j => by
      have hle : ∀ {C C' : Opens X}, (C ⊓ W) ⊓ (C' ⊓ W) ≤ (C ⊓ C') ⊓ W := fun {C C'} =>
        le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right)
      cases i <;> cases j
      · rfl
      · exact ((resHom_resHom M (hle.trans (le_of_eq (congrArg (· ⊓ W) (inf_comm B A)))) _ q).symm.trans
          ((congrArg _ heq.symm).trans (resHom_resHom M _ _ p)))
      · exact ((resHom_resHom M hle _ p).symm.trans
          ((congrArg _ heq).trans (resHom_resHom M _ _ q)))
      · rfl)
  refine ⟨t, Eq.trans ?_ ((resHom_self _ le_rfl s).symm.trans rfl)⟩
  change f.val.app (op W) t = s
  refine (congr(($htot).val.app (op W) (f.val.app (op W) t))).symm.trans (Eq.trans ?_ hs')
  exact congrArg₂ (fun a b => ι₁.val.app (op W) a + ι₂.val.app (op W) b)
    ((congr(($hf₁).val.app (op W) t)).trans (ht true))
    ((congr(($hf₂).val.app (op W) t)).trans (ht false))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]

/-- A triangulated property of the extensions from two opens and from their intersection passes
to the union. -/
theorem prop_extendComplex_sup (hK : ∀ n, IsFlasqueModule (K.X n))
    (hA : P (DerivedCategory.Q.obj (extendComplex A K)))
    (hB : P (DerivedCategory.Q.obj (extendComplex B K)))
    (hAB : P (DerivedCategory.Q.obj (extendComplex (A ⊓ B) K))) :
    P (DerivedCategory.Q.obj (extendComplex (A ⊔ B) K)) := by
  have hsum : (ShortComplex.mk (biprod.inl : extendComplex A K ⟶ _)
      (biprod.snd : _ ⟶ extendComplex B K) biprod.inl_snd).ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
  have h : P (DerivedCategory.Q.obj (extendComplex A K ⊞ extendComplex B K)) :=
    P.ext_of_isTriangulatedClosed₂ (DerivedCategory.triangleOfSES hsum)
      (DerivedCategory.triangleOfSES_distinguished hsum) hA hB
  have hS := shortExact_mayerVietoris (A := A) (B := B) hK
  exact P.ext_of_isTriangulatedClosed₁ (DerivedCategory.triangleOfSES hS)
    (DerivedCategory.triangleOfSES_distinguished hS) h hAB

/-- A triangulated property of the extensions from the opens of a family stable under
intersection holds for the extensions from their finite unions. -/
theorem prop_extendFromOpen_finset_sup (hK : ∀ n, IsFlasqueModule (K.X n))
    (S : Set (Opens X)) (hinf : ∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S)
    (h : ∀ U ∈ S, P (DerivedCategory.Q.obj (extendComplex U K))) (s : Finset (Opens X))
    (hs : ∀ U ∈ s, U ∈ S) : P (DerivedCategory.Q.obj (extendComplex (s.sup id) K)) := by
  classical
  suffices ∀ (n : ℕ) (s : Finset (Opens X)), s.card ≤ n → (∀ U ∈ s, U ∈ S) →
      P (DerivedCategory.Q.obj (extendComplex (s.sup id) K)) from this _ s le_rfl hs
  intro n
  induction n with
  | zero =>
    intro s hn _
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn), Finset.sup_empty]
    refine P.prop_of_isZero (DerivedCategory.Q.map_isZero ?_)
    rw [IsZero.iff_id_eq_zero]
    ext i : 1
    exact (isZero_extendFromOpen_bot (K.X i)).eq_of_src _ _
  | succ n ih =>
    intro s hn hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
    · exact ih ∅ (by simp) hs
    have hcard : (s.erase U).card ≤ n := by
      rw [Finset.card_erase_of_mem hU]; omega
    rw [← Finset.insert_erase hU, Finset.sup_insert]
    refine prop_extendComplex_sup P hK (h U (hs U hU))
      (ih _ hcard fun V hV => hs V (Finset.mem_of_mem_erase hV)) ?_
    have heq : id U ⊓ (s.erase U).sup id = ((s.erase U).image (U ⊓ ·)).sup id := by
      rw [Finset.sup_inf_distrib_left, Finset.sup_image]
      rfl
    rw [heq]
    exact ih _ (Finset.card_image_le.trans hcard) fun V hV => by
      obtain ⟨V, hV', rfl⟩ := Finset.mem_image.1 hV
      exact hinf U (hs U hU) V (hs V (Finset.mem_of_mem_erase hV'))

end MayerVietoris

end ClassicalLanglands
