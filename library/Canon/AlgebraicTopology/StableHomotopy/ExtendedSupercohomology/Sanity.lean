import Canon.AlgebraicTopology.StableHomotopy.BrownComenetzDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ExtendedSupercohomology
import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum.Sanity
import Canon.Lemmas.StableHomotopy.IntegerShift
import Canon.Lemmas.StableHomotopy.NegativeStems
import Canon.Lemmas.StableHomotopy.StableHopf
import Canon.Lemmas.StableHomotopy.StemCharacter
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Tests for extended supercohomology

The coefficient spectrum is unique up to isomorphism, and so is the theory with its suspension
homomorphisms, which are bijections onto the classes of `X × S¹` that vanish on `X`. Its value at a
point in the degree `n` is `π_{-n}` of the coefficient spectrum: `ℂˣ` for `n = 0`, the characters of
the stable stems `π_1` and `π_2` for `n = 1` and `n = 2`, and trivial in every other degree; the
value at the empty space is trivial. Neither the point spectrum nor the sphere spectrum is a
coefficient spectrum, and zero is no suspension homomorphism.
-/

namespace ExtendedSupercohomology

universe u

open CategoryTheory Opposite SequentialSpectrum FurtherTheory FurtherTheory.CircleProduct

variable {E E' I : SequentialSpectrum.{u}}

/-- The identity of a spectrum is a universal cover exactly at the levels below its homotopy. -/
theorem isUniversalCover_id_iff (E : SequentialSpectrum.{u}) (k : ℤ) :
    IsUniversalCover k (𝟙 E) ↔ ∀ i : ℤ, i < k → Subsingleton (E.homotopyGroup i) := by
  refine ⟨fun h => h.1.subsingleton_homotopyGroup, fun h => ⟨⟨h, fun i _ =>
    ⟨fun a b hab => by rwa [Hom.homotopyGroupMap_id, Hom.homotopyGroupMap_id] at hab,
      fun b => ⟨b, Hom.homotopyGroupMap_id i b⟩⟩⟩, fun B _ => ?_⟩⟩
  convert Function.bijective_id with g
  simp

/-- The source of a connective cover has no homotopy below the level: it is its own cover. -/
theorem isConnectiveCover_id_of {k : ℤ} {f : E ⟶ I} (h : IsConnectiveCover k f) :
    IsConnectiveCover k (𝟙 E) :=
  ((isUniversalCover_id_iff E k).2 h.subsingleton_homotopyGroup).1

/-- The sphere spectrum is its own universal cover at the level `0`. -/
theorem isUniversalCover_zero_id_sphereSpectrum :
    IsUniversalCover 0 (𝟙 sphereSpectrum.{u}) :=
  (isUniversalCover_id_iff _ 0).2 subsingleton_homotopyGroup_sphereSpectrum_of_neg

/-- The groups `π_i` of a coefficient spectrum are trivial below the degree `-2`, the Majorana
layer, and above the degree `0`, the layer of scalars. -/
theorem IsCoefficientSpectrum.subsingleton_homotopyGroup (h : IsCoefficientSpectrum E) (i : ℤ)
    (hi : i < -2 ∨ 0 < i) : Subsingleton (E.homotopyGroup i) := by
  obtain ⟨I, ε, f, hI, hf, -⟩ := h
  rcases hi with hi | hi
  · exact hf.subsingleton_homotopyGroup i hi
  · have := hI.subsingleton_homotopyGroup_of_pos i hi
    exact (Equiv.ofBijective _ (hf.bijective_homotopyGroupMap i (by omega))).subsingleton

/-- The group `π_0` of a coefficient spectrum is the group `ℂˣ` of scalars. -/
theorem IsCoefficientSpectrum.nonempty_mulEquiv_zero (h : IsCoefficientSpectrum E) :
    Nonempty (E.homotopyGroup 0 ≃* ℂˣ) := by
  obtain ⟨I, ε, f, hI, hf, -⟩ := h
  exact ⟨(MulEquiv.ofBijective _ (hf.bijective_homotopyGroupMap 0 (by norm_num))).trans
    (MulEquiv.ofBijective ε hI.bijective_character)⟩

/-- The group `π_{-j}` of a coefficient spectrum, for `j ≤ 2`, is the group of characters of the
stable stem `π_j`. -/
theorem IsCoefficientSpectrum.nonempty_mulEquiv_neg (h : IsCoefficientSpectrum E) (j : ℕ)
    (hj : j ≤ 2) :
    Nonempty (E.homotopyGroup (-(j : ℤ)) ≃* (sphereSpectrum.{u}.homotopyGroup j →* ℂˣ)) := by
  obtain ⟨I, ε, f, hI, hf, -⟩ := h
  obtain ⟨e⟩ := hI.nonempty_mulEquiv_homotopyGroup_neg j
  exact ⟨(MulEquiv.ofBijective _ (hf.bijective_homotopyGroupMap _ (by omega))).trans e⟩

/-- Any two coefficient spectra are isomorphic in the homotopy category of spectra. -/
theorem IsCoefficientSpectrum.nonempty_iso (h : IsCoefficientSpectrum E)
    (h' : IsCoefficientSpectrum E') :
    Nonempty (toHomotopyCategory.obj E ≅ toHomotopyCategory.obj E') := by
  obtain ⟨I, ε, f, hI, hf, hu⟩ := h
  obtain ⟨I', ε', f', hI', hf', hu'⟩ := h'
  obtain ⟨e, -, -⟩ := hI.existsUnique_iso hI'
  have hE := isConnectiveCover_id_of hf
  have hE' := isConnectiveCover_id_of hf'
  obtain ⟨a, ha⟩ := (hu' E hE).2 (toHomotopyCategory.map f ≫ e.hom)
  obtain ⟨b, hb⟩ := (hu E' hE').2 (toHomotopyCategory.map f' ≫ e.inv)
  simp only at ha hb
  refine ⟨⟨a, b, (hu E hE).1 ?_,
    (hu' E' hE').1 ?_⟩⟩
  · simp only [Category.assoc, hb, Category.id_comp]
    rw [← Category.assoc, ha, Category.assoc, e.hom_inv_id, Category.comp_id]
  · simp only [Category.assoc, ha, Category.id_comp]
    rw [← Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- An isomorphism of spectra in the homotopy category gives isomorphisms of all their shifts. -/
theorem nonempty_iso_shift (e : toHomotopyCategory.obj E ≅ toHomotopyCategory.obj E') (n : ℤ) :
    Nonempty (toHomotopyCategory.obj (suspension^[n.toNat] (loop^[(-n).toNat] E)) ≅
      toHomotopyCategory.obj (suspension^[n.toNat] (loop^[(-n).toNat] E'))) := by
  have hl : ∀ b : ℕ, Nonempty (toHomotopyCategory.obj (loop^[b] E) ≅
      toHomotopyCategory.obj (loop^[b] E')) := fun b => by
    induction b with
    | zero => exact ⟨e⟩
    | succ b ih =>
      obtain ⟨i⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨hoLoop.mapIso i⟩
  generalize n.toNat = a
  induction a with
  | zero => exact hl _
  | succ a ih =>
    obtain ⟨i⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hoSuspension.mapIso i⟩

/-- The suspension of spectra is additive on the homotopy category. -/
theorem additive_hoSuspension : hoSuspension.{u}.Additive :=
  have : hoLoop.{u}.Additive := Functor.additive_of_preserves_binary_products _
  hoSuspensionLoopAdjunction.{u}.left_adjoint_additive

/-- The collapse `Σ^∞₊ (X × S¹) → ΣΣ^∞₊ X` is natural in the space `X`. -/
theorem suspensionPlus_map_circleCollapse {X Y : TopCat.{u}} (f : X ⟶ Y) :
    suspensionPlus.map (timesCircle.map f) ≫ circleCollapse Y =
      circleCollapse X ≫ hoSuspension.map (suspensionPlus.map f) := by
  refine (toHomotopyCategory.map_comp _ _).symm.trans
    ((congrArg toHomotopyCategory.map ?_).trans (toHomotopyCategory.map_comp _ _))
  refine PlusSpectrum.hom_ext fun a => ?_
  revert a
  refine congrFun (CircleFamily.ext fun a => ?_)
  refine (collapse_glue Y (f a.1, a.2)).trans ?_
  exact congrArg (Hom.app (suspensionMap (suspensionSpectrumMap
    ⟨Sum.map f id, f.hom.continuous.sumMap continuous_id⟩ rfl)) 0) (collapse_glue X a).symm

/-- The spectrum `Σ^n E` in the homotopy category. -/
noncomputable abbrev hoShift (E : SequentialSpectrum.{u}) (n : ℤ) : HomotopyCategory.{u} :=
  toHomotopyCategory.obj (suspension^[n.toNat] (loop^[(-n).toNat] E))

/-- The suspension of classes of degree `n`, for a given isomorphism of `ΣΣ^n E` with
`Σ^{n+1} E`. -/
noncomputable def suspendHom {n : ℤ} (ε : hoSuspension.obj (hoShift E n) ≅ hoShift E (n + 1))
    (X : TopCat.{u}) : (suspensionPlus.obj X ⟶ hoShift E n) →+
      (suspensionPlus.obj (timesCircle.obj X) ⟶ hoShift E (n + 1)) :=
  .mk' (fun a => circleCollapse X ≫ hoSuspension.map a ≫ ε.hom) fun a b => by
    have := additive_hoSuspension.{u}
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The suspension homomorphisms of the theory represented by `E`, for given isomorphisms `ε n` of
`ΣΣ^n E` with `Σ^{n+1} E`. -/
noncomputable def representedSuspension
    (ε : ∀ n : ℤ, hoSuspension.obj (hoShift E n) ≅ hoShift E (n + 1)) (n : ℤ) :
    representedCohomology E n ⟶ timesCircle.op ⋙ representedCohomology E (n + 1) where
  app X := AddCommGrpCat.ofHom (suspendHom (ε n) X.unop)
  naturality X Y f := by
    ext (a : suspensionPlus.obj X.unop ⟶ hoShift E n)
    show circleCollapse Y.unop ≫ hoSuspension.map (suspensionPlus.map f.unop ≫ a) ≫ (ε n).hom =
      suspensionPlus.map (timesCircle.map f.unop) ≫
        circleCollapse X.unop ≫ hoSuspension.map a ≫ (ε n).hom
    rw [← Category.assoc (suspensionPlus.map _), suspensionPlus_map_circleCollapse,
      Functor.map_comp, Category.assoc, Category.assoc]

/-- A sequence indexed by the integers whose neighbours are related, built from its term at `0`. -/
theorem exists_int_sequence {A : ℤ → Type*} {R : ∀ n, A n → A (n + 1) → Prop}
    (up : ∀ n a, ∃ b, R n a b) (down : ∀ n b, ∃ a, R n a b) (a₀ : A 0) :
    ∃ a : ∀ n, A n, ∀ n, R n (a n) (a (n + 1)) := by
  have up' : ∀ (m n : ℤ) (h : m + 1 = n) (a : A m), ∃ b : A n, R m a (h ▸ b) := by
    rintro m _ rfl a
    exact up m a
  have down' : ∀ (m n : ℤ) (h : m + 1 = n) (b : A n), ∃ a : A m, R m a (h ▸ b) := by
    rintro m _ rfl b
    exact down m b
  choose f hf using up'
  choose g hg using down'
  let p (k : ℕ) : A k := k.rec a₀ fun k a => f k (k + 1 : ℕ) (by simp) a
  let q (k : ℕ) : A (.negSucc k) :=
    k.rec (g (.negSucc 0) 0 (by simp) a₀) fun k a => g (.negSucc (k + 1)) (.negSucc k) (by omega) a
  let a : ∀ n, A n := fun | .ofNat k => p k | .negSucc k => q k
  have key : ∀ (m n : ℤ) (h : m + 1 = n), R m (a m) (h ▸ a n) := by
    rintro (k | _ | k) n h
    · obtain rfl : n = (k + 1 : ℕ) := by rw [← h]; simp
      exact hf k (k + 1 : ℕ) h (p k)
    · obtain rfl : n = 0 := by rw [← h]; simp
      exact hg (.negSucc 0) 0 h a₀
    · obtain rfl : n = .negSucc k := by omega
      exact hg (.negSucc (k + 1)) (.negSucc k) h (q k)
  exact ⟨a, fun n => key n _ rfl⟩

/-- An isomorphism of spectra in the homotopy category gives isomorphisms of all their shifts that
commute with given suspension isomorphisms. -/
theorem exists_iso_shift (e : toHomotopyCategory.obj E ≅ toHomotopyCategory.obj E')
    (ε : ∀ n : ℤ, hoSuspension.obj (hoShift E n) ≅ hoShift E (n + 1))
    (ε' : ∀ n : ℤ, hoSuspension.obj (hoShift E' n) ≅ hoShift E' (n + 1)) :
    ∃ j : ∀ n, hoShift E n ≅ hoShift E' n,
      ∀ n, (ε n).hom ≫ (j (n + 1)).hom = hoSuspension.map (j n).hom ≫ (ε' n).hom :=
  exists_int_sequence (A := fun n => hoShift E n ≅ hoShift E' n)
    (R := fun n a b => (ε n).hom ≫ b.hom = hoSuspension.map a.hom ≫ (ε' n).hom)
    (fun n a => ⟨(ε n).symm ≪≫ hoSuspension.mapIso a ≪≫ ε' n, by simp⟩)
    (fun n b => ⟨hoSuspension.preimageIso (ε n ≪≫ b ≪≫ (ε' n).symm), by simp⟩) e

/-- The functors `X ↦ [Σ^∞₊ X, Σ^n E]` are represented by `E`, whichever isomorphisms of `ΣΣ^n E`
with `Σ^{n+1} E` their suspension homomorphisms are made of. -/
theorem isRepresentedBy_self (ε : ∀ n : ℤ, hoSuspension.obj (hoShift E n) ≅ hoShift E (n + 1)) :
    IsRepresentedBy E (representedCohomology E) (representedSuspension ε) :=
  ⟨fun _ => Iso.refl _, ε, fun _ _ _ => rfl⟩

/-- Every spectrum represents a theory. -/
theorem exists_isRepresentedBy (E : SequentialSpectrum.{u}) :
    ∃ σ, IsRepresentedBy E (representedCohomology E) σ :=
  ⟨_, isRepresentedBy_self fun n => (nonempty_iso_suspension_shift (X := E) n).some⟩

/-- **The theory represented by a coefficient spectrum is extended supercohomology.** -/
theorem IsCoefficientSpectrum.exists_isExtendedSupercohomology (h : IsCoefficientSpectrum E) :
    ∃ σ, IsExtendedSupercohomology (representedCohomology E) σ :=
  (exists_isRepresentedBy E).imp fun _ hσ => ⟨E, h, hσ⟩

variable {SH SH' : ℤ → TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
  {σ : ∀ n, SH n ⟶ timesCircle.op ⋙ SH (n + 1)} {σ' : ∀ n, SH' n ⟶ timesCircle.op ⋙ SH' (n + 1)}

/-- The condition on the suspension homomorphisms as an equality of natural transformations. -/
theorem comp_whiskerLeft_eq {φ : ∀ n, SH n ≅ representedCohomology E n}
    {ε : ∀ n : ℤ, hoSuspension.obj (hoShift E n) ≅ hoShift E (n + 1)}
    (h : ∀ (n : ℤ) (X : TopCat.{u}ᵒᵖ) (a : (SH n).obj X),
      (φ (n + 1)).hom.app (timesCircle.op.obj X) ((σ n).app X a) =
        circleCollapse X.unop ≫ hoSuspension.map ((φ n).hom.app X a) ≫ (ε n).hom) (n : ℤ) :
    σ n ≫ Functor.whiskerLeft timesCircle.op (φ (n + 1)).hom =
      (φ n).hom ≫ representedSuspension ε n := by
  ext X a
  exact h n X a

/-- Theories represented by isomorphic spectra are isomorphic, by natural isomorphisms that commute
with the suspension homomorphisms. -/
theorem IsRepresentedBy.exists_iso (h : IsRepresentedBy E SH σ) (h' : IsRepresentedBy E' SH' σ')
    (e : toHomotopyCategory.obj E ≅ toHomotopyCategory.obj E') : ∃ i : ∀ n, SH n ≅ SH' n,
      ∀ n, σ n ≫ Functor.whiskerLeft timesCircle.op (i (n + 1)).hom = (i n).hom ≫ σ' n := by
  obtain ⟨φ, ε, hσ⟩ := h
  obtain ⟨φ', ε', hσ'⟩ := h'
  obtain ⟨j, hj⟩ := exists_iso_shift e ε ε'
  let J (n : ℤ) : representedCohomology E n ≅ representedCohomology E' n :=
    Functor.isoWhiskerLeft suspensionPlus.op (preadditiveYoneda.mapIso (j n))
  have hJ (n : ℤ) : representedSuspension ε n ≫ Functor.whiskerLeft timesCircle.op (J (n + 1)).hom =
      (J n).hom ≫ representedSuspension ε' n := by
    ext X (a : suspensionPlus.obj X.unop ⟶ hoShift E n)
    show (circleCollapse X.unop ≫ hoSuspension.map a ≫ (ε n).hom) ≫ (j (n + 1)).hom =
      circleCollapse X.unop ≫ hoSuspension.map (a ≫ (j n).hom) ≫ (ε' n).hom
    rw [Functor.map_comp, Category.assoc, Category.assoc, hj, Category.assoc]
  refine ⟨fun n => φ n ≪≫ J n ≪≫ (φ' n).symm, fun n => ?_⟩
  have h₁ := comp_whiskerLeft_eq hσ n
  have h₂ := comp_whiskerLeft_eq hσ' n
  rw [← cancel_mono (Functor.whiskerLeft timesCircle.op (φ' (n + 1)).hom), Category.assoc,
    Category.assoc, h₂, ← Functor.whiskerLeft_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc, Functor.whiskerLeft_comp, reassoc_of% h₁, hJ]

/-- **Uniqueness.**  Any two extended supercohomology theories are isomorphic, by natural
isomorphisms that commute with the suspension homomorphisms. -/
theorem IsExtendedSupercohomology.exists_iso (h : IsExtendedSupercohomology SH σ)
    (h' : IsExtendedSupercohomology SH' σ') : ∃ i : ∀ n, SH n ≅ SH' n,
      ∀ n, σ n ≫ Functor.whiskerLeft timesCircle.op (i (n + 1)).hom = (i n).hom ≫ σ' n := by
  obtain ⟨E, hE, h⟩ := h
  obtain ⟨E', hE', h'⟩ := h'
  obtain ⟨e⟩ := hE.nonempty_iso hE'
  exact h.exists_iso h' e

/-- The inclusion `x ↦ (x, 0)` of a space in its product with the circle. -/
def atZero (X : TopCat.{u}) : X ⟶ timesCircle.obj X :=
  TopCat.ofHom ⟨fun x => (x, 0), by fun_prop⟩

/-- The suspension spectrum of the product with the circle is the sum of that of the space and of
its suspension. -/
theorem exists_splitting (X : TopCat.{u}) :
    ∃ (s : hoSuspension.obj (suspensionPlus.obj X) ⟶ suspensionPlus.obj (timesCircle.obj X))
      (p : suspensionPlus.obj (timesCircle.obj X) ⟶ suspensionPlus.obj X),
      suspensionPlus.map (atZero X) ≫ circleCollapse X = 0 ∧ s ≫ circleCollapse X = 𝟙 _ ∧
        p ≫ suspensionPlus.map (atZero X) + circleCollapse X ≫ s = 𝟙 _ := by
  obtain ⟨s, h₁, h₂⟩ := exists_section X
  have h : suspensionPlus.map (atZero X) = toHomotopyCategory.map (CircleProduct.inclusion X) :=
    congrArg toHomotopyCategory.map (PlusSpectrum.hom_ext fun _ => rfl)
  refine ⟨s, toHomotopyCategory.map (projection X), ?_, h₁, ?_⟩
  · rw [h]
    exact (toHomotopyCategory.map_comp _ _).symm.trans
      ((congrArg toHomotopyCategory.map (inclusion_collapse X)).trans (Functor.map_zero _ _ _))
  · rw [h]
    exact h₂

/-- Suspension is a bijection of the classes on a space onto the classes on its product with the
circle that vanish on the space. -/
theorem bijOn_suspendHom {n : ℤ} (ε : hoSuspension.obj (hoShift E n) ≅ hoShift E (n + 1))
    (X : TopCat.{u}) : Set.BijOn (suspendHom ε X) Set.univ
      {b | suspensionPlus.map (atZero X) ≫ b = 0} := by
  obtain ⟨s, p, h₀, h₁, h₂⟩ := exists_splitting X
  refine ⟨fun a _ => ?_, fun a _ b _ h => ?_, fun b hb => ⟨hoSuspension.preimage (s ≫ b ≫ ε.inv),
    trivial, ?_⟩⟩
  · show suspensionPlus.map (atZero X) ≫ circleCollapse X ≫ hoSuspension.map a ≫ ε.hom = 0
    rw [reassoc_of% h₀, Limits.zero_comp]
  · have h : s ≫ circleCollapse X ≫ hoSuspension.map a ≫ ε.hom =
      s ≫ circleCollapse X ≫ hoSuspension.map b ≫ ε.hom := congrArg (s ≫ ·) h
    rw [reassoc_of% h₁, reassoc_of% h₁] at h
    exact hoSuspension.map_injective ((cancel_mono ε.hom).1 h)
  · show circleCollapse X ≫ hoSuspension.map (hoSuspension.preimage (s ≫ b ≫ ε.inv)) ≫ ε.hom = b
    have hb : suspensionPlus.map (atZero X) ≫ b = 0 := hb
    have h := congrArg (· ≫ b) h₂
    simpa [Preadditive.add_comp, hb] using h

/-- **The suspension isomorphism.**  Suspension is a bijection of `SH n X` onto the classes of
`SH (n + 1) (X × S¹)` that vanish on `X × {0}`. -/
theorem IsRepresentedBy.bijOn_suspension (h : IsRepresentedBy E SH σ) (n : ℤ) (X : TopCat.{u}) :
    Set.BijOn ((σ n).app (op X)) Set.univ {b | (SH (n + 1)).map (atZero X).op b = 0} := by
  obtain ⟨φ, ε, hσ⟩ := h
  let e (m : ℤ) (Y : TopCat.{u}) : (SH m).obj (op Y) ≃+ (suspensionPlus.obj Y ⟶ hoShift E m) :=
    ((φ m).app (op Y)).addCommGroupIsoToAddEquiv
  have h₁ (a : (SH n).obj (op X)) :
      e (n + 1) (timesCircle.obj X) ((σ n).app (op X) a) = suspendHom (ε n) X (e n X a) := hσ n _ a
  have h₂ (b : (SH (n + 1)).obj (op (timesCircle.obj X))) :
      e (n + 1) X ((SH (n + 1)).map (atZero X).op b) =
        suspensionPlus.map (atZero X) ≫ e (n + 1) (timesCircle.obj X) b :=
    NatTrans.naturality_apply (φ (n + 1)).hom (atZero X).op b
  obtain ⟨h₃, h₄, h₅⟩ := bijOn_suspendHom (ε n) X
  refine ⟨fun a _ => (e (n + 1) X).map_eq_zero_iff.1 ?_, fun a _ b _ h => (e n X).injective
    (h₄ trivial trivial ?_), fun b hb => ?_⟩
  · rw [h₂, h₁]
    exact h₃ trivial
  · rw [← h₁, ← h₁, h]
  · obtain ⟨a, -, ha⟩ := h₅ (a := e (n + 1) (timesCircle.obj X) b) (by
      rw [Set.mem_ofPred_eq, ← h₂]
      exact (e (n + 1) X).map_eq_zero_iff.2 hb)
    refine ⟨(e n X).symm a, trivial, (e (n + 1) (timesCircle.obj X)).injective ?_⟩
    rw [h₁, AddEquiv.apply_symm_apply, ha]

/-- The suspension isomorphism of extended supercohomology. -/
theorem IsExtendedSupercohomology.bijOn_suspension (h : IsExtendedSupercohomology SH σ) (n : ℤ)
    (X : TopCat.{u}) :
    Set.BijOn ((σ n).app (op X)) Set.univ {b | (SH (n + 1)).map (atZero X).op b = 0} :=
  let ⟨_, _, h⟩ := h
  h.bijOn_suspension n X

/-- The spectrum `Σ^∞₊` of a point is the sphere spectrum. -/
theorem nonempty_iso_suspensionPlus_punit :
    Nonempty (suspensionPlus.{u}.obj (TopCat.of PUnit.{u + 1}) ≅
      toHomotopyCategory.obj sphereSpectrum.{u}) := by
  let g : C(PUnit.{u + 1} ⊕ PUnit.{u + 1}, ULift.{u} Bool) :=
    ⟨Sum.elim (fun _ => ⟨true⟩) fun _ => ⟨false⟩, continuous_const.sumElim continuous_const⟩
  let g' : C(ULift.{u} Bool, PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
    ⟨fun b => cond b.down (Sum.inl PUnit.unit) (Sum.inr PUnit.unit),
      continuous_of_discreteTopology⟩
  refine ⟨toHomotopyCategory.mapIso
    ⟨suspensionSpectrumMap g rfl, suspensionSpectrumMap g' rfl, ?_, ?_⟩⟩
  · ext n z
    induction z using Quotient.inductionOn with
    | _ q => obtain ⟨v, ⟨⟩ | ⟨⟩⟩ := q <;> rfl
  · ext n z
    induction z using Quotient.inductionOn with
    | _ q => obtain ⟨v, ⟨⟨⟩⟩⟩ := q <;> rfl

/-- The theory represented by a spectrum `E` has at a point in the degree `n` the group
`π_{-n} E`. -/
theorem nonempty_addEquiv_representedCohomology_punit (E : SequentialSpectrum.{u}) (n : ℤ) :
    Nonempty ((representedCohomology E n).obj (op (TopCat.of PUnit.{u + 1})) ≃+
      Additive (E.homotopyGroup (-n))) := by
  obtain ⟨i⟩ := nonempty_iso_suspensionPlus_punit.{u}
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_shift E n (-n)
  obtain ⟨d⟩ := nonempty_mulEquiv_homotopyGroup_of_eq
    (suspension^[n.toNat] (loop^[(-n).toNat] E)) (k := 0) (k' := -n + n) (by omega)
  let s : HomotopyClasses sphereSpectrum.{u} (suspension^[n.toNat] (loop^[(-n).toNat] E)) ≃+
      Additive ((suspension^[n.toNat] (loop^[(-n).toNat] E)).homotopyGroup 0) :=
    { (sphereHomotopyClassesEquiv _).trans Additive.ofMul with
      map_add' := fun φ ψ => congrArg Additive.ofMul (sphereHomotopyClassesEquiv_add φ ψ) }
  exact ⟨(((preadditiveYoneda.obj _).mapIso i.symm.op).addCommGroupIsoToAddEquiv.trans s).trans
    (MulEquiv.toAdditive (d.trans c))⟩

/-- At a point, `SH^0` is the group `ℂˣ`. -/
theorem IsExtendedSupercohomology.nonempty_addEquiv_zero_punit
    (h : IsExtendedSupercohomology SH σ) :
    Nonempty ((SH 0).obj (op (TopCat.of PUnit.{u + 1})) ≃+ Additive ℂˣ) := by
  obtain ⟨E, hE, φ, ε, -⟩ := h
  obtain ⟨e⟩ := nonempty_addEquiv_representedCohomology_punit E 0
  obtain ⟨c⟩ := hE.nonempty_mulEquiv_zero
  exact ⟨(((φ 0).app _).addCommGroupIsoToAddEquiv.trans e).trans (MulEquiv.toAdditive c)⟩

/-- At a point, `SH^1` and `SH^2` are the characters of the stable stems `π_1` and `π_2`. -/
theorem IsExtendedSupercohomology.nonempty_addEquiv_punit (h : IsExtendedSupercohomology SH σ)
    (j : ℕ) (hj : j ≤ 2) :
    Nonempty ((SH j).obj (op (TopCat.of PUnit.{u + 1})) ≃+
      Additive (sphereSpectrum.{u}.homotopyGroup j →* ℂˣ)) := by
  obtain ⟨E, hE, φ, ε, -⟩ := h
  obtain ⟨e⟩ := nonempty_addEquiv_representedCohomology_punit E j
  obtain ⟨c⟩ := hE.nonempty_mulEquiv_neg j hj
  exact ⟨(((φ j).app _).addCommGroupIsoToAddEquiv.trans e).trans
    { Additive.toMul.trans (c.toEquiv.trans Additive.ofMul) with
      map_add' := fun a b => congrArg Additive.ofMul (map_mul c a.toMul b.toMul) }⟩

/-- At a point, `SH^n` is trivial unless `0 ≤ n ≤ 2`. -/
theorem IsExtendedSupercohomology.subsingleton_punit (h : IsExtendedSupercohomology SH σ) (n : ℤ)
    (hn : n < 0 ∨ 2 < n) : Subsingleton ((SH n).obj (op (TopCat.of PUnit.{u + 1}))) := by
  obtain ⟨E, hE, φ, ε, -⟩ := h
  obtain ⟨e⟩ := nonempty_addEquiv_representedCohomology_punit E n
  have := hE.subsingleton_homotopyGroup (-n) (by omega)
  have : Subsingleton (Additive (E.homotopyGroup (-n))) := this
  exact (((φ n).app _).addCommGroupIsoToAddEquiv.trans e).toEquiv.subsingleton

/-- The theory represented by the suspension of the sphere spectrum vanishes at a point in the
degree `1`: a degree `n` reads the group `π_{-n}`. -/
theorem subsingleton_representedCohomology_suspension_sphereSpectrum :
    Subsingleton ((representedCohomology sphereSpectrum.{u}.suspension 1).obj
      (op (TopCat.of PUnit.{u + 1}))) := by
  obtain ⟨e⟩ := nonempty_addEquiv_representedCohomology_punit sphereSpectrum.{u}.suspension 1
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension sphereSpectrum.{u} 1 (-2)
  have := subsingleton_homotopyGroup_sphereSpectrum_of_neg.{u} (-2) (by norm_num)
  have : Subsingleton (Additive (sphereSpectrum.{u}.suspension.homotopyGroup (-1))) :=
    (MulEquiv.toEquiv c).subsingleton
  exact e.toEquiv.subsingleton

/-- The value of a represented theory at the empty space is trivial. -/
theorem subsingleton_representedCohomology_empty (E : SequentialSpectrum.{u}) (n : ℤ) :
    Subsingleton ((representedCohomology E n).obj (op (TopCat.of PEmpty.{u + 1}))) := by
  have hs : ∀ k : ℤ, Subsingleton ((suspensionSpectrum (PEmpty.{u + 1} ⊕ PUnit.{u + 1})
      (Sum.inr PUnit.unit)).homotopyGroup k) := fun k => by
    have : ∀ m, Subsingleton
        ((suspensionSpectrum (PEmpty.{u + 1} ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit)).space m) :=
      fun m => ⟨fun a b => by
        have : Subsingleton (PEmpty.{u + 1} ⊕ PUnit.{u + 1}) :=
          ⟨fun x y => by rcases x with ⟨⟨⟩⟩ | x; rcases y with ⟨⟨⟩⟩ | y; rfl⟩
        induction a, b using Quotient.inductionOn₂ with
        | _ p q => exact Quotient.sound (Or.inr
            ⟨Or.inr (Subsingleton.elim _ _), Or.inr (Subsingleton.elim _ _)⟩)⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨j, x, rfl⟩ := homotopyGroupOf_surjective _ k a
    obtain ⟨i, y, rfl⟩ := homotopyGroupOf_surjective _ k b
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        rw [show p = GenLoop.const from GenLoop.ext _ _ fun _ => Subsingleton.elim _ _,
          show q = GenLoop.const from GenLoop.ext _ _ fun _ => Subsingleton.elim _ _]
        exact (map_one _).trans (map_one _).symm
  obtain ⟨i⟩ := (nonempty_iso_point_iff _).2 hs
  exact ⟨fun a b => (cancel_epi i.inv).1 (by
    have h0 : 𝟙 (toHomotopyCategory.obj point.{u}) = 0 := pointIsTerminalHo.hom_ext _ _
    exact ((Category.id_comp _).symm.trans (by rw [h0, Limits.zero_comp])).trans
      ((Category.id_comp _).symm.trans (by rw [h0, Limits.zero_comp])).symm)⟩

/-- The value of extended supercohomology at the empty space is trivial. -/
theorem IsExtendedSupercohomology.subsingleton_empty (h : IsExtendedSupercohomology SH σ) (n : ℤ) :
    Subsingleton ((SH n).obj (op (TopCat.of PEmpty.{u + 1}))) := by
  obtain ⟨E, -, φ, ε, -⟩ := h
  have := subsingleton_representedCohomology_empty E n
  exact ((φ n).app _).addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- The point spectrum is not a coefficient spectrum: it lacks the scalars. -/
theorem not_isCoefficientSpectrum_point : ¬ IsCoefficientSpectrum point.{u} := fun h => by
  obtain ⟨c⟩ := h.nonempty_mulEquiv_zero
  have : Subsingleton ℂˣ := c.toEquiv.symm.subsingleton
  exact absurd (congrArg Units.val (Subsingleton.elim (-1 : ℂˣ) 1)) (by norm_num)

/-- The sphere spectrum is not a coefficient spectrum: its group `π_0` is cyclic, while `ℂˣ` has
two different elements of order at most two and is not trivial. -/
theorem not_isCoefficientSpectrum_sphereSpectrum :
    ¬ IsCoefficientSpectrum sphereSpectrum.{u} := fun h => by
  obtain ⟨c⟩ := h.nonempty_mulEquiv_zero
  let φ := sphereHomotopyGroupZeroEquiv.{u}.trans c
  obtain ⟨n, hn⟩ := φ.surjective (-1)
  have hne : (n : Multiplicative ℤ) ≠ 1 := fun h1 => by
    rw [h1, map_one] at hn
    exact absurd (congrArg Units.val hn) (by norm_num)
  have hsq : n * n = 1 := φ.injective (by rw [map_mul, hn, map_one, neg_one_mul, neg_neg])
  exact hne (Multiplicative.toAdd.injective (by
    have := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_mul, toAdd_one] at this ⊢
    omega))

/-- The theory represented by the point spectrum is not extended supercohomology, whatever its
suspension homomorphisms. -/
theorem not_isExtendedSupercohomology_point
    (σ : ∀ n, representedCohomology point.{u} n ⟶
      timesCircle.op ⋙ representedCohomology point.{u} (n + 1)) :
    ¬ IsExtendedSupercohomology (representedCohomology point.{u}) σ := fun h => by
  obtain ⟨e⟩ := h.nonempty_addEquiv_zero_punit
  obtain ⟨p⟩ := nonempty_addEquiv_representedCohomology_punit point.{u} 0
  have : Subsingleton (Additive (point.{u}.homotopyGroup (-0))) :=
    inferInstanceAs (Subsingleton (point.{u}.homotopyGroup (-0)))
  have : Subsingleton (Additive ℂˣ) := (e.symm.trans p).toEquiv.subsingleton
  exact absurd (congrArg Units.val (congrArg Additive.toMul
    (Subsingleton.elim (Additive.ofMul (-1 : ℂˣ)) (Additive.ofMul 1)))) (by norm_num)

/-- **The suspension homomorphisms matter**: zero is none for stable cohomotopy, the theory that the
sphere spectrum represents. -/
theorem not_isRepresentedBy_zero :
    ¬ IsRepresentedBy sphereSpectrum.{u} (representedCohomology sphereSpectrum.{u})
      fun _ => 0 := fun h => by
  obtain ⟨e⟩ := nonempty_addEquiv_representedCohomology_punit sphereSpectrum.{u} 0
  have h₁ := (h.bijOn_suspension 0 (TopCat.of PUnit)).injOn
  have h₂ : Subsingleton (sphereSpectrum.{u}.homotopyGroup (-0)) :=
    ⟨fun a b => Additive.ofMul.injective (e.symm.injective (h₁ trivial trivial rfl))⟩
  have h₃ : Subsingleton (sphereSpectrum.{u}.homotopyGroup 0) := h₂
  exact not_subsingleton (Multiplicative ℤ) sphereHomotopyGroupZeroEquiv.{u}.toEquiv.subsingleton

end ExtendedSupercohomology
