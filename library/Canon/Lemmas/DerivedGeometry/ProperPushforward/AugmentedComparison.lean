import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Cohomology inside the cohomology of an augmented system

Let a functor `T` on a triangulated category take values in systems on the finite subsets of a
finite index set, with homological component at the empty set, and let the other components be
exact on the triangles of a class of objects.  If every object of the class starts a triangle in
the class whose second object has exact augmented complex and no higher cohomology, then the
cohomology of the component at the empty set embeds into that of the complex in every degree.

## Main definitions and results

* `CategoryTheory.FinsetComplex.IsAugmentedExact`: exactness of the augmented complex;
* `CategoryTheory.FinsetComplex.exists_mono_shift_homology`: the embedding.
-/

universe w v u v' u'

noncomputable section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.FinsetComplex

variable {ι : Type w} [LinearOrder ι] [Fintype ι] {B : Type u} [Category.{v} B] [Abelian B]

section Maps

variable {G G' G'' : Finset ι ⥤ B}

omit [LinearOrder ι] in
/-- The components of a map of complexes. -/
theorem mapObj_π (α : G ⟶ G') (n : ℕ) (s : Simplex ι n) :
    mapObj α n ≫ Pi.π (fun s : Simplex ι n ↦ G'.obj s.1) s =
      Pi.π (fun s : Simplex ι n ↦ G.obj s.1) s ≫ α.app s.1 :=
  Pi.map_π _ _

theorem map_comp (α : G ⟶ G') (β : G' ⟶ G'') : map (α ≫ β) = map α ≫ map β :=
  HomologicalComplex.hom_ext _ _ fun n ↦ Pi.hom_ext _ _ fun s ↦ by
    simp [map_f]

theorem map_zero : map (0 : G ⟶ G') = 0 :=
  HomologicalComplex.hom_ext _ _ fun n ↦ Pi.hom_ext _ _ fun s ↦ by
    show mapObj (0 : G ⟶ G') n ≫ _ = (0 : obj G n ⟶ obj G' n) ≫ _
    simp

omit [LinearOrder ι] in
/-- The augmentation is natural. -/
theorem augmentation_naturality (α : G ⟶ G') :
    augmentation G ≫ mapObj α 0 = α.app ∅ ≫ augmentation G' := by
  refine Pi.hom_ext _ _ fun s ↦ ?_
  rw [Category.assoc, mapObj_π, Category.assoc]
  simp only [augmentation, Pi.lift_π_assoc, Pi.lift_π]
  exact α.naturality _

end Maps

/-- The short complex of complexes of a short complex of systems. -/
abbrev mapShortComplex (S : ShortComplex (Finset ι ⥤ B)) : ShortComplex (CochainComplex B ℕ) :=
  ShortComplex.mk (map S.f) (map S.g) (by rw [← map_comp, S.zero, map_zero])

/-- The complexes of systems that are short exact on the nonempty subsets are short exact. -/
theorem shortExact_mapShortComplex (S : ShortComplex (Finset ι ⥤ B))
    (hS : ∀ s : Finset ι, s.Nonempty →
      (S.map ((evaluation (Finset ι) B).obj s)).ShortExact) :
    (mapShortComplex S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hs (s : Simplex ι n) : (S.map ((evaluation (Finset ι) B).obj s.1)).ShortExact :=
    hS s.1 (Finset.card_pos.1 (by omega))
  have hf (s : Simplex ι n) : Mono (S.f.app s.1) := (hs s).mono_f
  have hg (s : Simplex ι n) : Epi (S.g.app s.1) := (hs s).epi_g
  have : Mono (mapObj S.f n) := Pi.map_mono _
  have : Epi (mapObj S.g n) := by
    let α : Discrete.functor (fun s : Simplex ι n ↦ S.X₂.obj s.1) ⟶
        Discrete.functor (fun s : Simplex ι n ↦ S.X₃.obj s.1) :=
      Discrete.natTrans fun s ↦ S.g.app s.as.1
    have (s : Discrete (Simplex ι n)) : Epi (α.app s) := hg s.as
    have : Epi α := NatTrans.epi_of_epi_app _
    have : HasFiniteBiproducts B := HasFiniteBiproducts.of_hasFiniteProducts
    have : PreservesFiniteColimits (lim (J := Discrete (Simplex ι n)) (C := B)) :=
      preservesFiniteColimits_of_natIso HasBiproductsOfShape.colimIsoLim
    have h : Epi ((lim (J := Discrete (Simplex ι n)) (C := B)).map α) := Functor.map_epi _ _
    exact h
  refine @ShortComplex.ShortExact.mk _ _ _ _ ?_ (by assumption) (by assumption)
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A (x : A ⟶ obj S.X₂ n) (hx : x ≫ mapObj S.g n = 0)
  have hx' (s : Simplex ι n) : (x ≫ Pi.π (fun s : Simplex ι n ↦ S.X₂.obj s.1) s) ≫
      S.g.app s.1 = 0 := by
    rw [Category.assoc, ← mapObj_π, reassoc_of% hx, zero_comp]
  have hm (s : Simplex ι n) : Mono (S.map ((evaluation (Finset ι) B).obj s.1)).f := (hs s).mono_f
  refine ⟨A, 𝟙 A, inferInstance, Pi.lift fun s ↦ (hs s).exact.lift _ (hx' s), ?_⟩
  show 𝟙 A ≫ x = Pi.lift (fun s ↦ (hs s).exact.lift _ (hx' s)) ≫ mapObj S.f n
  refine Pi.hom_ext _ _ fun s ↦ ?_
  rw [Category.id_comp]
  refine Eq.trans ?_ ((congrArg (Pi.lift (fun s ↦ (hs s).exact.lift _ (hx' s)) ≫ ·)
    (mapObj_π S.f n s).symm).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Pi.lift_π_assoc (fun s ↦ (hs s).exact.lift _ (hx' s)) s (S.f.app s.1)).symm
  exact ((hs s).exact.lift_f _ (hx' s)).symm

variable (G : Finset ι ⥤ B)

/-- The augmentation, into the cycles in degree zero. -/
def toCycles : G.obj ∅ ⟶ (complex G).cycles 0 :=
  (complex G).liftCycles (augmentation G : G.obj ∅ ⟶ (complex G).X 0) 1 (CochainComplex.next ℕ 0)
    (by rw [complex_d]; exact augmentation_comp_d G)

theorem toCycles_iCycles : toCycles G ≫ (complex G).iCycles 0 = augmentation G :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

/-- The augmentation, into the cohomology in degree zero. -/
def toHomology : G.obj ∅ ⟶ (complex G).homology 0 :=
  toCycles G ≫ (complex G).homologyπ 0

theorem toHomology_naturality {G G' : Finset ι ⥤ B} (α : G ⟶ G') :
    toHomology G ≫ HomologicalComplex.homologyMap (map α) 0 = α.app ∅ ≫ toHomology G' := by
  rw [toHomology, toHomology, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((complex G').iCycles 0), Category.assoc, Category.assoc,
    HomologicalComplex.cyclesMap_i]
  exact (reassoc_of% (toCycles_iCycles G)) _ |>.trans
    ((augmentation_naturality α).trans (congrArg (_ ≫ ·) (toCycles_iCycles G').symm))

instance : IsIso ((complex G).homologyπ 0) := by
  refine (complex G).isIso_homologyπ ((ComplexShape.up ℕ).prev 0) 0 rfl ?_
  exact (complex G).shape _ _ (by simp)

theorem mono_toHomology [hG : Mono (augmentation G)] : Mono (toHomology G) := by
  have : Mono (toCycles G ≫ (complex G).iCycles 0) := (toCycles_iCycles G).symm ▸ hG
  have : Mono (toCycles G) := mono_of_mono _ ((complex G).iCycles 0)
  exact mono_comp _ _

/-- The augmented complex is exact. -/
structure IsAugmentedExact (G : Finset ι ⥤ B) : Prop where
  mono : Mono (augmentation G)
  exact_zero : (ShortComplex.mk (augmentation G) (d G 0) (augmentation_comp_d G)).Exact
  exact_succ (n : ℕ) : (ShortComplex.mk (d G n) (d G (n + 1)) (d_comp_d G n)).Exact

variable {G}

theorem IsAugmentedExact.of_isIso_insert (j : ι)
    [∀ s, IsIso (trans G (Finset.subset_insert j s))] : IsAugmentedExact G :=
  ⟨mono_of_mono_fac (augmentation_comp_contractionZero G j), exact_augmentation G j,
    FinsetComplex.exact_succ G j⟩

theorem IsAugmentedExact.epi_toHomology (hG : IsAugmentedExact G) : Epi (toHomology G) := by
  have : Epi (toCycles G) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro A x
    have hx : (x ≫ (complex G).iCycles 0) ≫ d G 0 = 0 :=
      (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) ((congrArg ((complex G).iCycles 0 ≫ ·)
        (complex_d G 0).symm).trans ((complex G).iCycles_d 0 (0 + 1)))).trans comp_zero)
    obtain ⟨A', π, hπ, a, ha⟩ := hG.exact_zero.exact_up_to_refinements
      (x ≫ (complex G).iCycles 0) hx
    refine ⟨A', π, hπ, a, (cancel_mono ((complex G).iCycles 0)).1 ?_⟩
    exact (Category.assoc _ _ _).trans (ha.trans
      ((congrArg (a ≫ ·) (toCycles_iCycles G).symm).trans (Category.assoc _ _ _).symm))
  exact epi_comp _ _

theorem IsAugmentedExact.isZero_homology (hG : IsAugmentedExact G) (n : ℕ) :
    IsZero ((complex G).homology (n + 1)) := by
  refine ((HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).2 ?_).isZero_homology
  refine ShortComplex.exact_of_iso ?_ (hG.exact_succ n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans ((complex_d G n).trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans ((complex_d G (n + 1)).trans (Category.comp_id _).symm))

section Sum

variable {G' : Finset ι ⥤ B}

/-- A map of systems commutes with the differentials. -/
theorem mapObj_d (α : G ⟶ G') (n : ℕ) : mapObj α n ≫ d G' n = d G n ≫ mapObj α (n + 1) := by
  have h := (map α).comm n (n + 1)
  simp only [complex_d, map_f] at h
  exact h

omit [LinearOrder ι] in
/-- The components of a map of systems are additive. -/
theorem mapObj_sum {J : Type*} [Fintype J] (α : J → (G ⟶ G')) (n : ℕ) :
    mapObj (∑ j, α j) n = ∑ j, mapObj (α j) n :=
  Pi.hom_ext _ _ fun s ↦ by
    simp [Preadditive.sum_comp, Preadditive.comp_sum, NatTrans.app_sum]

/-- A sum of systems with exact augmented complexes has an exact augmented complex. -/
theorem IsAugmentedExact.of_sum_eq_id {J : Type*} [Fintype J] {Gj : J → Finset ι ⥤ B}
    (a : ∀ j, G ⟶ Gj j) (b : ∀ j, Gj j ⟶ G) (hid : ∑ j, a j ≫ b j = 𝟙 G)
    (hG : ∀ j, IsAugmentedExact (Gj j)) : IsAugmentedExact G := by
  have happ : ∑ j, (a j).app ∅ ≫ (b j).app ∅ = 𝟙 (G.obj ∅) := by
    rw [← NatTrans.id_app, ← hid, NatTrans.app_sum]; rfl
  have hobj (n : ℕ) : ∑ j, mapObj (a j) n ≫ mapObj (b j) n = 𝟙 (obj G n) := by
    have h := mapObj_sum (fun j ↦ a j ≫ b j) n
    rw [hid] at h
    have hc (j : J) : mapObj (a j ≫ b j) n = mapObj (a j) n ≫ mapObj (b j) n :=
      Pi.hom_ext _ _ fun s ↦ by simp
    simp only [hc] at h
    rw [← h]
    exact Pi.hom_ext _ _ fun s ↦ by simp
  have key {S : ShortComplex B} {T : J → ShortComplex B} (φ : ∀ j, S ⟶ T j) (ψ : ∀ j, T j ⟶ S)
      (h₁ : ∑ j, (φ j).τ₁ ≫ (ψ j).τ₁ = 𝟙 S.X₁) (h₂ : ∑ j, (φ j).τ₂ ≫ (ψ j).τ₂ = 𝟙 S.X₂)
      (h₃ : ∑ j, (φ j).τ₃ ≫ (ψ j).τ₃ = 𝟙 S.X₃) (hT : ∀ j, (T j).Exact) : S.Exact := by
    have h : ∑ j, φ j ≫ ψ j = 𝟙 S := ShortComplex.hom_ext _ _
      ((map_sum (AddMonoidHom.mk' (fun χ : S ⟶ S ↦ χ.τ₁) fun _ _ ↦ rfl) _ _).trans h₁)
      ((map_sum (AddMonoidHom.mk' (fun χ : S ⟶ S ↦ χ.τ₂) fun _ _ ↦ rfl) _ _).trans h₂)
      ((map_sum (AddMonoidHom.mk' (fun χ : S ⟶ S ↦ χ.τ₃) fun _ _ ↦ rfl) _ _).trans h₃)
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero,
      ← ShortComplex.homologyMap_id, ← h]
    change (ShortComplex.homologyFunctor B).map (∑ j, φ j ≫ ψ j) = 0
    rw [Functor.map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Functor.map_comp, ((ShortComplex.exact_iff_isZero_homology _).1 (hT j)).eq_of_src
      ((ShortComplex.homologyFunctor B).map (ψ j)) 0]
    exact comp_zero
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · refine Preadditive.mono_of_cancel_zero _ fun {Z} x hx ↦ ?_
    have hx' (j : J) : x ≫ (a j).app ∅ = 0 := by
      have := (hG j).mono
      rw [← cancel_mono (augmentation (Gj j)), Category.assoc, ← augmentation_naturality,
        reassoc_of% hx, zero_comp, zero_comp]
    calc x = x ≫ ∑ j, (a j).app ∅ ≫ (b j).app ∅ := by rw [happ, Category.comp_id]
      _ = 0 := by simp [Preadditive.comp_sum, reassoc_of% hx']
  · refine key (T := fun j ↦ ShortComplex.mk _ _ (augmentation_comp_d (Gj j)))
      (fun j ↦ ShortComplex.homMk ((a j).app ∅) (mapObj (a j) 0) (mapObj (a j) 1)
        (augmentation_naturality _).symm (mapObj_d _ 0))
      (fun j ↦ ShortComplex.homMk ((b j).app ∅) (mapObj (b j) 0) (mapObj (b j) 1)
        (augmentation_naturality _).symm (mapObj_d _ 0)) happ (hobj 0) (hobj 1) fun j ↦ (hG j).exact_zero
  · refine key (T := fun j ↦ ShortComplex.mk _ _ (d_comp_d (Gj j) n))
      (fun j ↦ ShortComplex.homMk (mapObj (a j) n) (mapObj (a j) (n + 1)) (mapObj (a j) (n + 2))
        (mapObj_d _ _) (mapObj_d _ _))
      (fun j ↦ ShortComplex.homMk (mapObj (b j) n) (mapObj (b j) (n + 1)) (mapObj (b j) (n + 2))
        (mapObj_d _ _) (mapObj_d _ _)) (hobj n) (hobj (n + 1)) (hobj (n + 2)) fun j ↦ (hG j).exact_succ n

/-- An additive functor to systems has an exact augmented complex at an object whose identity is a
sum of maps through objects at which it has one. -/
theorem IsAugmentedExact.obj_of_sum_eq_id {C : Type u'} [Category.{v'} C] [Preadditive C]
    (T : C ⥤ Finset ι ⥤ B) [T.Additive] {J : Type*} [Fintype J] {M : C} {N : J → C}
    (a : ∀ j, M ⟶ N j) (b : ∀ j, N j ⟶ M) (hid : ∑ j, a j ≫ b j = 𝟙 M)
    (hN : ∀ j, IsAugmentedExact (T.obj (N j))) : IsAugmentedExact (T.obj M) :=
  IsAugmentedExact.of_sum_eq_id (fun j ↦ T.map (a j)) (fun j ↦ T.map (b j))
    (by simp only [← T.map_comp, ← T.map_sum, hid, T.map_id]) hN

end Sum

section Comparison

variable {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : C ⥤ Finset ι ⥤ B)

/-- The component at the empty set. -/
abbrev atEmpty : C ⥤ B := T ⋙ (evaluation (Finset ι) B).obj ∅

variable [(atEmpty T).IsHomological] [(atEmpty T).ShiftSequence ℤ] [T.PreservesZeroMorphisms]
  (P : ObjectProperty C)

/-- The component at the empty set in degree zero. -/
abbrev isoShiftEmpty (X : C) : ((atEmpty T).shift (0 : ℤ)).obj X ≅ (T.obj X).obj ∅ :=
  ((atEmpty T).isoShiftZero ℤ).app X

/-- **Cohomology embeds into that of the complex.** -/
theorem exists_mono_shift_homology
    (hses : ∀ T' : Triangle C, ∀ hT' : T' ∈ distTriang C, P T'.obj₁ → P T'.obj₂ → P T'.obj₃ →
      ∀ s : Finset ι, s.Nonempty →
        (((shortComplexOfDistTriangle T' hT').map T).map
          ((evaluation (Finset ι) B).obj s)).ShortExact)
    (hneg : ∀ X, P X → IsZero (((atEmpty T).shift (-1 : ℤ)).obj X))
    (hres : ∀ X, P X → ∃ (L Y : C) (f : X ⟶ L) (g : L ⟶ Y) (δ : Y ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ P L ∧ P Y ∧ IsAugmentedExact (T.obj L) ∧
        ∀ n : ℕ, IsZero (((atEmpty T).shift ((n + 1 : ℕ) : ℤ)).obj L))
    (q : ℕ) {X : C} (hX : P X) :
    ∃ m : ((atEmpty T).shift (q : ℤ)).obj X ⟶ (complex (T.obj X)).homology q, Mono m := by
  have h0 : ∀ X, P X → Mono (toHomology (T.obj X)) := fun X hX ↦ by
    obtain ⟨L, Y, f, g, δ, hT', hL, hY, haug, -⟩ := hres X hX
    have hf : Mono (((atEmpty T).shift (0 : ℤ)).map f) :=
      ((atEmpty T).homologySequence_exact₁ _ hT' (-1) 0 (by simp)).mono_g
        ((hneg Y hY).eq_of_src _ _)
    have hf' : Mono ((T.map f).app ∅) := by
      have h : (isoShiftEmpty T X).inv ≫ ((atEmpty T).shift (0 : ℤ)).map f ≫
          (isoShiftEmpty T L).hom = (T.map f).app ∅ :=
        NatIso.naturality_1 ((atEmpty T).isoShiftZero ℤ) f
      rw [← h]
      infer_instance
    have := haug.mono
    have : Mono (augmentation (T.obj X)) :=
      mono_of_mono_fac (f := mapObj (T.map f) 0) (h := (T.map f).app ∅ ≫ augmentation (T.obj L))
        (augmentation_naturality (T.map f))
    exact mono_toHomology _
  induction q generalizing X with
  | zero => exact ⟨(isoShiftEmpty T X).hom ≫ toHomology (T.obj X), by
      have := h0 X hX
      exact mono_comp _ _⟩
  | succ q ih =>
    obtain ⟨L, Y, f, g, δ, hT', hL, hY, haug, hzero⟩ := hres X hX
    let K := mapShortComplex ((shortComplexOfDistTriangle _ hT').map T)
    have hK : K.ShortExact := shortExact_mapShortComplex _ (hses _ hT' hX hL hY)
    have hepi : Epi ((atEmpty T).homologySequenceδ (Triangle.mk f g δ) (q : ℤ) ((q + 1 : ℕ) : ℤ)
        (by simp)) :=
      ((atEmpty T).homologySequence_exact₁ _ hT' _ _ (by simp)).epi_f ((hzero q).eq_of_tgt _ _)
    have hexact := (atEmpty T).homologySequence_exact₃ _ hT' (q : ℤ) ((q + 1 : ℕ) : ℤ) (by simp)
    cases q with
    | succ q =>
      obtain ⟨m, hm⟩ := ih hY
      let δh : ((atEmpty T).shift ((q + 1 : ℕ) : ℤ)).obj Y ⟶
          ((atEmpty T).shift ((q + 1 + 1 : ℕ) : ℤ)).obj X :=
        (atEmpty T).homologySequenceδ (Triangle.mk f g δ) ((q + 1 : ℕ) : ℤ)
        ((q + 1 + 1 : ℕ) : ℤ) (Nat.cast_add_one (R := ℤ) (q + 1)).symm
      have : Mono δh := hexact.mono_g ((hzero q).eq_of_src _ _)
      have : Epi δh := hepi
      have := isIso_of_mono_of_epi δh
      let β : (complex (T.obj Y)).homology (q + 1) ⟶ (complex (T.obj X)).homology (q + 1 + 1) :=
        hK.δ (q + 1) (q + 1 + 1) rfl
      have : Mono β := hK.mono_δ (q + 1) (q + 1 + 1) rfl (haug.isZero_homology q)
      have : Mono (m ≫ β) := mono_comp _ _
      exact ⟨inv δh ≫ m ≫ β, mono_comp _ _⟩
    | zero =>
      let c (Z : C) : ((atEmpty T).shift (0 : ℤ)).obj Z ⟶ (complex (T.obj Z)).homology 0 :=
        (isoShiftEmpty T Z).hom ≫ toHomology (T.obj Z)
      let δh : ((atEmpty T).shift (0 : ℤ)).obj Y ⟶ ((atEmpty T).shift (1 : ℤ)).obj X :=
        (atEmpty T).homologySequenceδ (Triangle.mk f g δ) (0 : ℤ) 1 (zero_add 1)
      let β : (complex (T.obj Y)).homology 0 ⟶ (complex (T.obj X)).homology 1 := hK.δ 0 1 rfl
      let γ : (complex (T.obj L)).homology 0 ⟶ (complex (T.obj Y)).homology 0 :=
        HomologicalComplex.homologyMap (map (T.map g)) 0
      let gh : ((atEmpty T).shift (0 : ℤ)).obj L ⟶ ((atEmpty T).shift (0 : ℤ)).obj Y :=
        ((atEmpty T).shift (0 : ℤ)).map g
      have hc : gh ≫ c Y = c L ≫ γ :=
        calc gh ≫ c Y = (gh ≫ (isoShiftEmpty T Y).hom) ≫ toHomology (T.obj Y) :=
              (Category.assoc _ _ _).symm
          _ = ((isoShiftEmpty T L).hom ≫ (T.map g).app ∅) ≫ toHomology (T.obj Y) :=
              congrArg (· ≫ _) (((atEmpty T).isoShiftZero ℤ).hom.naturality g)
          _ = (isoShiftEmpty T L).hom ≫ (toHomology (T.obj L) ≫ γ) := by
              rw [Category.assoc, toHomology_naturality]
          _ = _ := (Category.assoc _ _ _).symm
      have hgδ : gh ≫ δh = 0 := (atEmpty T).comp_homologySequenceδ _ hT' 0 1 (zero_add 1)
      have hγβ : γ ≫ β = 0 := hK.comp_δ 0 1 rfl
      have := h0 Y hY
      have : Mono (c Y) := mono_comp _ _
      have := haug.epi_toHomology
      have : Epi (c L) := epi_comp _ _
      have hexact' : (ShortComplex.mk gh δh hgδ).Exact := hexact
      have : Epi δh := hepi
      have hm : gh ≫ c Y ≫ β = 0 := by rw [reassoc_of% hc, hγβ, comp_zero]
      let m := hexact'.desc (c Y ≫ β) hm
      have hδm : δh ≫ m = c Y ≫ β := hexact'.g_desc (c Y ≫ β) hm
      refine ⟨m, Preadditive.mono_of_cancel_zero (m : ((atEmpty T).shift (1 : ℤ)).obj X ⟶ _)
        fun {Z} z hz ↦ ?_⟩
      obtain ⟨Z₁, π₁, hπ₁, a, ha⟩ := surjective_up_to_refinements_of_epi δh z
      have hac : (a ≫ c Y) ≫ β = 0 := by
        rw [Category.assoc, ← hδm, ← reassoc_of% ha, hz, comp_zero]
      obtain ⟨Z₂, π₂, hπ₂, (b : Z₂ ⟶ (complex (T.obj L)).homology 0), (hb : π₂ ≫ a ≫ c Y = b ≫ γ)⟩ :=
        (hK.homology_exact₃ 0 1 rfl).exact_up_to_refinements (a ≫ c Y) hac
      obtain ⟨Z₃, π₃, hπ₃, b', hb'⟩ := surjective_up_to_refinements_of_epi (c L) b
      have e : π₃ ≫ π₂ ≫ a = b' ≫ gh := by
        rw [← cancel_mono (c Y), Category.assoc, Category.assoc, Category.assoc, hc, hb,
          reassoc_of% hb']
      rw [← cancel_epi π₁, ← cancel_epi π₂, ← cancel_epi π₃, comp_zero, comp_zero, comp_zero]
      calc π₃ ≫ π₂ ≫ π₁ ≫ z = (π₃ ≫ π₂ ≫ a) ≫ δh := by
            rw [Category.assoc, Category.assoc]
            exact congrArg (fun w ↦ π₃ ≫ π₂ ≫ w) ha
        _ = 0 := by rw [e, Category.assoc, hgδ, comp_zero]

end Comparison

end CategoryTheory.FinsetComplex

end
