import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Arrows universal along a morphism of the base

Let `π : 𝒳 ⥤ 𝒮` be a functor and `f : R ⟶ S`.  An arrow `e : c ⟶ b` over `𝟙 S`, together with a
cocartesian arrow `φ : a ⟶ b` over `f`, is universal along `f` if it factors every such pair out
of `c` by a unique arrow over `𝟙 R`: it is then the unit at `c` of a left adjoint of transport
along `f`.  Universal arrows compose.  A commutative square of the base preserves universal
arrows if their transports along the vertical sides are universal again, which is the
Beck–Chevalley condition for the square; squares with this property paste (compare Lurie,
*Higher algebra*, Definition 4.7.4.13 and Lemma 4.7.4.15).

## Main definitions and results

* `CategoryTheory.Functor.IsUniversalAlong`: the universal arrows.
* `CategoryTheory.Functor.PreservesUniversalAlong`: the squares that preserve them.
* `CategoryTheory.Functor.IsUniversalAlong.comp`: composition.
* `CategoryTheory.Functor.PreservesUniversalAlong.comp`: pasting.
* `CategoryTheory.Functor.PreservesUniversalAlong.of_exists`: one universal pair for each object
  suffices.
* `CategoryTheory.Functor.preservesUniversalAlong_id`: squares with horizontal identities.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] (π : 𝒳 ⥤ 𝒮)

/-- Every morphism out of the image of an object has a strongly cocartesian lift. -/
def HasCocartesianLifts : Prop :=
  ∀ (a : 𝒳) {S : 𝒮} (f : π.obj a ⟶ S), ∃ (b : 𝒳) (φ : a ⟶ b), π.IsStronglyCocartesian f φ

/-- A lift of a morphism with prescribed source. -/
theorem HasCocartesianLifts.exists_lift {π : 𝒳 ⥤ 𝒮} (hπ : π.HasCocartesianLifts) {R S : 𝒮}
    (f : R ⟶ S) {a : 𝒳} (ha : π.obj a = R) :
    ∃ (b : 𝒳) (φ : a ⟶ b), π.IsStronglyCocartesian f φ := by
  subst ha
  exact hπ a f

/-- The pair of a cocartesian arrow `φ : a ⟶ b` over `f` and an arrow `e : c ⟶ b` over an
identity is *universal along* `f`. -/
structure IsUniversalAlong {R S : 𝒮} (f : R ⟶ S) {a b c : 𝒳} (φ : a ⟶ b) (e : c ⟶ b) : Prop where
  /-- The arrow `φ` is cocartesian over `f`. -/
  isStronglyCocartesian : π.IsStronglyCocartesian f φ
  /-- The arrow `e` lies over the identity. -/
  isHomLift : π.IsHomLift (𝟙 S) e
  /-- Every such pair out of `c` factors uniquely. -/
  existsUnique : ∀ ⦃a' b' : 𝒳⦄ (φ' : a' ⟶ b'), π.IsStronglyCocartesian f φ' →
    ∀ k : c ⟶ b', π.IsHomLift (𝟙 S) k →
      ∃! h : a ⟶ a', π.IsHomLift (𝟙 R) h ∧
        ∃ l : b ⟶ b', π.IsHomLift (𝟙 S) l ∧ φ ≫ l = h ≫ φ' ∧ e ≫ l = k

/-- Every object over the target of `f` has an arrow that is universal along `f`. -/
def HasUniversalAlong {R S : 𝒮} (f : R ⟶ S) : Prop :=
  ∀ c : 𝒳, π.obj c = S → ∃ (a b : 𝒳) (φ : a ⟶ b) (e : c ⟶ b), π.IsUniversalAlong f φ e

/-- The square `f ≫ v = u ≫ f'` *preserves universal arrows*: the transports along `u` and `v` of
a pair universal along `f` are universal along `f'`. -/
def PreservesUniversalAlong {R S R' S' : 𝒮} (f : R ⟶ S) (u : R ⟶ R') (v : S ⟶ S')
    (f' : R' ⟶ S') : Prop :=
  ∀ ⦃a b c : 𝒳⦄ (φ : a ⟶ b) (e : c ⟶ b), π.IsUniversalAlong f φ e →
    ∀ ⦃a₁ b₁ c₁ : 𝒳⦄ (χa : a ⟶ a₁) (χb : b ⟶ b₁) (χc : c ⟶ c₁) (φ₁ : a₁ ⟶ b₁) (e₁ : c₁ ⟶ b₁),
      π.IsStronglyCocartesian u χa → π.IsStronglyCocartesian v χb →
      π.IsStronglyCocartesian v χc → π.IsStronglyCocartesian f' φ₁ → π.IsHomLift (𝟙 S') e₁ →
      φ ≫ χb = χa ≫ φ₁ → χc ≫ e₁ = e ≫ χb → π.IsUniversalAlong f' φ₁ e₁

variable {π} {R S T : 𝒮} {f : R ⟶ S} {g : S ⟶ T}

/-- A composite of arrows over identities lies over the identity. -/
theorem isHomLift_id_comp {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c) [π.IsHomLift (𝟙 R) φ]
    [π.IsHomLift (𝟙 R) ψ] : π.IsHomLift (𝟙 R) (φ ≫ ψ) :=
  Category.comp_id (𝟙 R) ▸ IsHomLift.comp π (𝟙 R) (𝟙 R) φ ψ

/-- An arrow over an identity followed by one over `f` lies over `f`. -/
theorem isHomLift_comp_of_id_left {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c) [π.IsHomLift (𝟙 R) φ]
    [π.IsHomLift f ψ] : π.IsHomLift f (φ ≫ ψ) :=
  Category.id_comp f ▸ IsHomLift.comp π (𝟙 R) f φ ψ

/-- An arrow over `f` followed by one over an identity lies over `f`. -/
theorem isHomLift_comp_of_id_right {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c) [π.IsHomLift f φ]
    [π.IsHomLift (𝟙 S) ψ] : π.IsHomLift f (φ ≫ ψ) :=
  Category.comp_id f ▸ IsHomLift.comp π f (𝟙 S) φ ψ

/-- Two cocartesian arrows out of one object over one morphism differ by an isomorphism over the
identity. -/
theorem exists_iso_of_isStronglyCocartesian {a b b' : 𝒳} (φ : a ⟶ b) (φ' : a ⟶ b')
    [π.IsStronglyCocartesian f φ] [π.IsStronglyCocartesian f φ'] :
    ∃ j : b ≅ b', π.IsHomLift (𝟙 S) j.hom ∧ φ ≫ j.hom = φ' := by
  let l : b ⟶ b' := IsStronglyCocartesian.map π f φ (g := 𝟙 S) (Category.comp_id f).symm φ'
  let l' : b' ⟶ b := IsStronglyCocartesian.map π f φ' (g := 𝟙 S) (Category.comp_id f).symm φ
  have hl : φ ≫ l = φ' := IsStronglyCocartesian.fac π f φ _ _
  have hl' : φ' ≫ l' = φ := IsStronglyCocartesian.fac π f φ' _ _
  have hb : π.IsHomLift (𝟙 S) (𝟙 b) := IsHomLift.id (IsHomLift.codomain_eq π f φ)
  have hb' : π.IsHomLift (𝟙 S) (𝟙 b') := IsHomLift.id (IsHomLift.codomain_eq π f φ')
  have : π.IsHomLift (𝟙 S) (l ≫ l') := isHomLift_id_comp l l'
  have : π.IsHomLift (𝟙 S) (l' ≫ l) := isHomLift_id_comp l' l
  refine ⟨⟨l, l', ?_, ?_⟩, (inferInstance : π.IsHomLift (𝟙 S) l), hl⟩
  · exact IsStronglyCocartesian.ext π f φ (𝟙 S) (by rw [reassoc_of% hl, hl', Category.comp_id])
  · exact IsStronglyCocartesian.ext π f φ' (𝟙 S) (by rw [reassoc_of% hl', hl, Category.comp_id])

namespace IsUniversalAlong

variable {a b c : 𝒳} {φ : a ⟶ b} {e : c ⟶ b}

theorem obj_eq (h : π.IsUniversalAlong f φ e) : π.obj a = R :=
  have := h.isStronglyCocartesian
  IsHomLift.domain_eq π f φ

/-- An arrow out of a universal pair that fixes it is the identity. -/
theorem eq_id (h : π.IsUniversalAlong f φ e) (n : a ⟶ a) (l : b ⟶ b)
    (hn : π.IsHomLift (𝟙 R) n) (hl : π.IsHomLift (𝟙 S) l) (hsq : φ ≫ l = n ≫ φ)
    (he : e ≫ l = e) : n = 𝟙 a ∧ l = 𝟙 b := by
  have := h.isStronglyCocartesian
  have hb : π.IsHomLift (𝟙 S) (𝟙 b) := IsHomLift.id (IsHomLift.codomain_eq π f φ)
  have hn' : n = 𝟙 a := (h.existsUnique φ this e h.isHomLift).unique
    ⟨hn, l, hl, hsq, he⟩ ⟨IsHomLift.id h.obj_eq, 𝟙 b, hb, by simp, by simp⟩
  subst hn'
  exact ⟨rfl, IsStronglyCocartesian.ext π f φ (𝟙 S) (by simpa using hsq)⟩

/-- Two universal pairs out of one object differ by isomorphisms over identities. -/
theorem exists_iso (h : π.IsUniversalAlong f φ e) {a' b' : 𝒳} {φ' : a' ⟶ b'} {e' : c ⟶ b'}
    (h' : π.IsUniversalAlong f φ' e') :
    ∃ (i : a ≅ a') (j : b ≅ b'), π.IsHomLift (𝟙 R) i.hom ∧ π.IsHomLift (𝟙 S) j.hom ∧
      φ ≫ j.hom = i.hom ≫ φ' ∧ e ≫ j.hom = e' := by
  obtain ⟨n, ⟨hn, l, hl, hsq, he⟩, -⟩ := h.existsUnique φ' h'.isStronglyCocartesian e' h'.isHomLift
  obtain ⟨n', ⟨hn', l', hl', hsq', he'⟩, -⟩ :=
    h'.existsUnique φ h.isStronglyCocartesian e h.isHomLift
  obtain ⟨h₁, h₂⟩ := h.eq_id (n ≫ n') (l ≫ l') (isHomLift_id_comp n n') (isHomLift_id_comp l l')
    (by rw [reassoc_of% hsq, hsq', Category.assoc]) (by rw [reassoc_of% he, he'])
  obtain ⟨h₃, h₄⟩ := h'.eq_id (n' ≫ n) (l' ≫ l) (isHomLift_id_comp n' n) (isHomLift_id_comp l' l)
    (by rw [reassoc_of% hsq', hsq, Category.assoc]) (by rw [reassoc_of% he', he])
  exact ⟨⟨n, n', h₁, h₃⟩, ⟨l, l', h₂, h₄⟩, hn, hl, hsq, he⟩

/-- A pair isomorphic over identities to a universal one is universal. -/
theorem of_iso (h : π.IsUniversalAlong f φ e) {a' b' : 𝒳} {φ' : a' ⟶ b'} (i : a ≅ a')
    (j : b ≅ b') [π.IsHomLift (𝟙 R) i.hom] [π.IsHomLift (𝟙 S) j.hom]
    (hsq : φ ≫ j.hom = i.hom ≫ φ') : π.IsUniversalAlong f φ' (e ≫ j.hom) := by
  have := h.isStronglyCocartesian
  have := h.isHomLift
  have hi : π.IsHomLift (𝟙 R) i.inv := IsHomLift.lift_id_inv π R i
  have hj : π.IsHomLift (𝟙 S) j.inv := IsHomLift.lift_id_inv π S j
  have hφ' : φ' = i.inv ≫ φ ≫ j.hom := by rw [hsq, i.inv_hom_id_assoc]
  refine ⟨?_, isHomLift_id_comp e j.hom, fun a'' b'' φ'' hφ'' k hk => ?_⟩
  · have h₁ : π.IsStronglyCocartesian ((𝟙 R ≫ f) ≫ 𝟙 S) ((i.inv ≫ φ) ≫ j.hom) :=
      inferInstance
    rw [hφ']
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using h₁
  obtain ⟨n, ⟨hn, l, hl, hl', hl''⟩, huniq⟩ := h.existsUnique φ'' hφ'' k hk
  refine ⟨i.inv ≫ n, ⟨isHomLift_id_comp i.inv n, j.inv ≫ l, isHomLift_id_comp j.inv l, ?_, ?_⟩,
    fun n' ⟨hn', l', hl₁, hl₂, hl₃⟩ => ?_⟩
  · rw [hφ', Category.assoc, Category.assoc, j.hom_inv_id_assoc, hl', Category.assoc]
  · rw [Category.assoc, j.hom_inv_id_assoc, hl'']
  · rw [← huniq (i.hom ≫ n') ⟨isHomLift_id_comp i.hom n', j.hom ≫ l',
      isHomLift_id_comp j.hom l', by rw [reassoc_of% hsq, hl₂, Category.assoc],
      by rw [← hl₃, Category.assoc]⟩, i.inv_hom_id_assoc]

/-- A universal pair may be precomposed with an isomorphism over the identity. -/
theorem of_iso_left (h : π.IsUniversalAlong f φ e) {c' : 𝒳} (i : c' ≅ c)
    [π.IsHomLift (𝟙 S) i.hom] : π.IsUniversalAlong f φ (i.hom ≫ e) := by
  have := h.isHomLift
  have hi : π.IsHomLift (𝟙 S) i.inv := IsHomLift.lift_id_inv π S i
  refine ⟨h.isStronglyCocartesian, isHomLift_id_comp i.hom e, fun a' b' φ' hφ' k hk => ?_⟩
  obtain ⟨n, ⟨hn, l, hl, hl', hl''⟩, hu⟩ :=
    h.existsUnique φ' hφ' (i.inv ≫ k) (isHomLift_id_comp i.inv k)
  refine ⟨n, ⟨hn, l, hl, hl', by rw [Category.assoc, hl'', i.hom_inv_id_assoc]⟩,
    fun n' ⟨hn', l', hl₁, hl₂, hl₃⟩ => hu n' ⟨hn', l', hl₁, hl₂, ?_⟩⟩
  rw [← hl₃, Category.assoc, i.inv_hom_id_assoc]

/-- Universal arrows compose: transport the one along `f` along `g`. -/
theorem comp (hπ : π.HasCocartesianLifts) {m w w' : 𝒳} {ψ : m ⟶ w} {e : c ⟶ w}
    (hg : π.IsUniversalAlong g ψ e) {a b : 𝒳} {φ : a ⟶ b} {e₂ : m ⟶ b}
    (hf : π.IsUniversalAlong f φ e₂) (ψ' : b ⟶ w') [π.IsStronglyCocartesian g ψ'] (l : w ⟶ w')
    [π.IsHomLift (𝟙 T) l] (hl : ψ ≫ l = e₂ ≫ ψ') :
    π.IsUniversalAlong (f ≫ g) (φ ≫ ψ') (e ≫ l) := by
  have := hf.isStronglyCocartesian
  have := hg.isStronglyCocartesian
  have := hf.isHomLift
  have := hg.isHomLift
  refine ⟨inferInstance, isHomLift_id_comp e l, fun a' w'' χ hχ k hk => ?_⟩
  obtain ⟨b'', φ', hφ'⟩ := hπ.exists_lift f (IsHomLift.domain_eq π (f ≫ g) χ)
  let ψ'' : b'' ⟶ w'' := IsStronglyCocartesian.map π f φ' (g := g) rfl χ
  have hψ'' : φ' ≫ ψ'' = χ := IsStronglyCocartesian.fac π f φ' rfl χ
  have : π.IsStronglyCocartesian g ψ'' := by
    have : π.IsStronglyCocartesian (f ≫ g) (φ' ≫ ψ'') := hψ''.symm ▸ hχ
    exact IsStronglyCocartesian.of_comp π (f := f) (φ := φ')
  obtain ⟨n, ⟨hn, q, hq, hq₁, hq₂⟩, hnu⟩ := hg.existsUnique ψ'' this k hk
  obtain ⟨h, ⟨hh, r, hr, hr₁, hr₂⟩, hhu⟩ := hf.existsUnique φ' hφ' n hn
  have : π.IsHomLift g (r ≫ ψ'') := isHomLift_comp_of_id_left r ψ''
  let l' : w' ⟶ w'' := IsStronglyCocartesian.map π g ψ' (g := 𝟙 T) (Category.comp_id g).symm
    (r ≫ ψ'')
  have hl' : ψ' ≫ l' = r ≫ ψ'' := IsStronglyCocartesian.fac π g ψ' _ _
  have hll : π.IsHomLift (𝟙 T) (l ≫ l') := isHomLift_id_comp l l'
  have hlq : l ≫ l' = q := IsStronglyCocartesian.ext π g ψ (𝟙 T) (by
    rw [hq₁, reassoc_of% hl, hl', reassoc_of% hr₂])
  refine ⟨h, ⟨hh, l', inferInstance, ?_, ?_⟩, fun h₂ ⟨hh₂, l₂, hl₂, hl₂', hl₂''⟩ => hhu h₂ ?_⟩
  · rw [Category.assoc, hl', reassoc_of% hr₁, hψ'']
  · rw [Category.assoc, hlq, hq₂]
  have : π.IsHomLift f (h₂ ≫ φ') := isHomLift_comp_of_id_left h₂ φ'
  let r₂ : b ⟶ b'' := IsStronglyCocartesian.map π f φ (g := 𝟙 S) (Category.comp_id f).symm
    (h₂ ≫ φ')
  have hr₂' : φ ≫ r₂ = h₂ ≫ φ' := IsStronglyCocartesian.fac π f φ _ _
  have hl₃ : ψ' ≫ l₂ = r₂ ≫ ψ'' := by
    have : π.IsHomLift g (ψ' ≫ l₂) := isHomLift_comp_of_id_right ψ' l₂
    have : π.IsHomLift g (r₂ ≫ ψ'') := isHomLift_comp_of_id_left r₂ ψ''
    refine IsStronglyCocartesian.ext π f φ g ?_
    rw [← Category.assoc, hl₂', reassoc_of% hr₂', hψ'']
  refine ⟨hh₂, r₂, inferInstance, hr₂', hnu (e₂ ≫ r₂) ⟨isHomLift_id_comp e₂ r₂, l ≫ l₂,
    isHomLift_id_comp l l₂, ?_, ?_⟩⟩
  · rw [reassoc_of% hl, hl₃, Category.assoc]
  · rw [← Category.assoc, hl₂'']

/-- Universal arrows along `f` and along `g` give one along the composite. -/
theorem exists_comp (hπ : π.HasCocartesianLifts) {m w : 𝒳} {ψ : m ⟶ w} {e : c ⟶ w}
    (hg : π.IsUniversalAlong g ψ e) {a b : 𝒳} {φ : a ⟶ b} {e₂ : m ⟶ b}
    (hf : π.IsUniversalAlong f φ e₂) :
    ∃ (w' : 𝒳) (ψ' : b ⟶ w') (l : w ⟶ w'), π.IsStronglyCocartesian g ψ' ∧
      π.IsHomLift (𝟙 T) l ∧ ψ ≫ l = e₂ ≫ ψ' := by
  have := hf.isStronglyCocartesian
  have := hg.isStronglyCocartesian
  have := hf.isHomLift
  obtain ⟨w', ψ', hψ'⟩ := hπ.exists_lift g (IsHomLift.codomain_eq π f φ)
  have : π.IsHomLift g (e₂ ≫ ψ') := isHomLift_comp_of_id_left e₂ ψ'
  exact ⟨w', ψ', IsStronglyCocartesian.map π g ψ (g := 𝟙 T) (Category.comp_id g).symm (e₂ ≫ ψ'),
    hψ', inferInstance, IsStronglyCocartesian.fac π g ψ _ _⟩

end IsUniversalAlong

/-- Universal arrows along `f` and `g` give universal arrows along the composite. -/
theorem HasUniversalAlong.comp (hπ : π.HasCocartesianLifts) (hf : π.HasUniversalAlong f)
    (hg : π.HasUniversalAlong g) : π.HasUniversalAlong (f ≫ g) := fun c hc => by
  obtain ⟨m, w, ψ, e, hψ⟩ := hg c hc
  obtain ⟨a, b, φ, e₂, hφ⟩ := hf m hψ.obj_eq
  obtain ⟨w', ψ', l, hψ', hl, hsq⟩ := hψ.exists_comp hπ hφ
  exact ⟨a, w', φ ≫ ψ', e ≫ l, hψ.comp hπ hφ ψ' l hsq⟩

variable {R' S' T' : 𝒮} {u : R ⟶ R'} {w : S ⟶ S'} {v : T ⟶ T'} {f' : R' ⟶ S'} {g' : S' ⟶ T'}

/-- Squares that preserve universal arrows paste horizontally. -/
theorem PreservesUniversalAlong.comp (hπ : π.HasCocartesianLifts)
    (hfu : π.HasUniversalAlong f) (hgu : π.HasUniversalAlong g) (hfw : f ≫ w = u ≫ f')
    (hgv : g ≫ v = w ≫ g') (hf : π.PreservesUniversalAlong f u w f')
    (hg : π.PreservesUniversalAlong g w v g') :
    π.PreservesUniversalAlong (f ≫ g) u v (f' ≫ g') := by
  intro a₀ b₀ c φ₀ e₀ h₀ a₁ b₁ c₁ χa₀ χb₀ χc φ₁ e₁ hχa₀ hχb₀ hχc hφ₁ he₁ hsq he
  -- replace the given pair by a composite one
  obtain ⟨m, w₀, ψ, e, hψ⟩ := hgu c (by
    have := h₀.isHomLift
    exact IsHomLift.domain_eq π (𝟙 T) e₀)
  obtain ⟨a, b, φ, e₂, hφ⟩ := hfu m hψ.obj_eq
  obtain ⟨w', ψ', l, hψ', hl, hl'⟩ := hψ.exists_comp hπ hφ
  obtain ⟨i, j, hi, hj, hij, hej⟩ := (hψ.comp hπ hφ ψ' l hl').exists_iso h₀
  have := hφ.isStronglyCocartesian
  have := hψ.isStronglyCocartesian
  have := hψ.isHomLift
  have := hφ.isHomLift
  let χa : a ⟶ a₁ := i.hom ≫ χa₀
  let χb : w' ⟶ b₁ := j.hom ≫ χb₀
  have hχa : π.IsStronglyCocartesian u χa := by
    have : π.IsStronglyCocartesian (𝟙 R ≫ u) (i.hom ≫ χa₀) := inferInstance
    simpa only [Category.id_comp] using this
  have hχb : π.IsStronglyCocartesian v χb := by
    have : π.IsStronglyCocartesian (𝟙 T ≫ v) (j.hom ≫ χb₀) := inferInstance
    simpa only [Category.id_comp] using this
  have hsq' : (φ ≫ ψ') ≫ χb = χa ≫ φ₁ := by
    rw [← Category.assoc (φ ≫ ψ'), hij, Category.assoc, hsq, Category.assoc]
  have he' : χc ≫ e₁ = (e ≫ l) ≫ χb := by rw [he, ← Category.assoc (e ≫ l), hej]
  -- split the target pair and transport the two pieces
  obtain ⟨n₁, φ₁', hφ₁'⟩ := hπ.exists_lift f' (IsHomLift.domain_eq π (f' ≫ g') φ₁)
  let ψ₁' : n₁ ⟶ b₁ := IsStronglyCocartesian.map π f' φ₁' (g := g') rfl φ₁
  have hψ₁' : φ₁' ≫ ψ₁' = φ₁ := IsStronglyCocartesian.fac π f' φ₁' rfl φ₁
  have hψ₁'c : π.IsStronglyCocartesian g' ψ₁' := by
    have : π.IsStronglyCocartesian (f' ≫ g') (φ₁' ≫ ψ₁') := hψ₁'.symm ▸ hφ₁
    exact IsStronglyCocartesian.of_comp π (f := f') (φ := φ₁')
  let χn : b ⟶ n₁ := IsStronglyCocartesian.map π f φ (g := w) hfw.symm (χa ≫ φ₁')
  have hχn : φ ≫ χn = χa ≫ φ₁' := IsStronglyCocartesian.fac π f φ _ _
  have hχnc : π.IsStronglyCocartesian w χn := by
    have : π.IsStronglyCocartesian (f ≫ w) (φ ≫ χn) := by
      rw [hfw, hχn]
      infer_instance
    exact IsStronglyCocartesian.of_comp π (f := f) (φ := φ)
  have hψχ : χn ≫ ψ₁' = ψ' ≫ χb := by
    have : π.IsHomLift (g ≫ v) (ψ' ≫ χb) := inferInstance
    have : π.IsHomLift (g ≫ v) (χn ≫ ψ₁') := hgv ▸ (inferInstance :
      π.IsHomLift (w ≫ g') (χn ≫ ψ₁'))
    refine IsStronglyCocartesian.ext π f φ (g ≫ v) ?_
    rw [reassoc_of% hχn, hψ₁', ← Category.assoc, hsq']
  obtain ⟨m₁, χm, hχm⟩ := hπ.exists_lift w hψ.obj_eq
  have : π.IsHomLift w (e₂ ≫ χn) := isHomLift_comp_of_id_left e₂ χn
  let e₂' : m₁ ⟶ n₁ := IsStronglyCocartesian.map π w χm (g := 𝟙 S') (Category.comp_id w).symm
    (e₂ ≫ χn)
  have he₂' : χm ≫ e₂' = e₂ ≫ χn := IsStronglyCocartesian.fac π w χm _ _
  have hleft := hf φ e₂ hφ χa χn χm φ₁' e₂' hχa hχnc hχm hφ₁' inferInstance hχn he₂'
  obtain ⟨w₁, χw, hχw⟩ := hπ.exists_lift v (IsHomLift.codomain_eq π g ψ)
  have : π.IsHomLift (w ≫ g') (ψ ≫ χw) := hgv ▸ (inferInstance : π.IsHomLift (g ≫ v) (ψ ≫ χw))
  let ψ₁ : m₁ ⟶ w₁ := IsStronglyCocartesian.map π w χm (g := g') rfl (ψ ≫ χw)
  have hψ₁ : χm ≫ ψ₁ = ψ ≫ χw := IsStronglyCocartesian.fac π w χm rfl _
  have hψ₁c : π.IsStronglyCocartesian g' ψ₁ := by
    have : π.IsStronglyCocartesian (w ≫ g') (χm ≫ ψ₁) := by
      rw [← hgv, hψ₁]
      infer_instance
    exact IsStronglyCocartesian.of_comp π (f := w) (φ := χm)
  have : π.IsHomLift v (e ≫ χw) := isHomLift_comp_of_id_left e χw
  let e' : c₁ ⟶ w₁ := IsStronglyCocartesian.map π v χc (g := 𝟙 T') (Category.comp_id v).symm
    (e ≫ χw)
  have he'' : χc ≫ e' = e ≫ χw := IsStronglyCocartesian.fac π v χc _ _
  have hright := hg ψ e hψ χm χw χc ψ₁ e' hχm hχw hχc hψ₁c inferInstance hψ₁.symm he''
  have : π.IsHomLift v (l ≫ χb) := isHomLift_comp_of_id_left l χb
  let l₁ : w₁ ⟶ b₁ := IsStronglyCocartesian.map π v χw (g := 𝟙 T') (Category.comp_id v).symm
    (l ≫ χb)
  have hl₁ : χw ≫ l₁ = l ≫ χb := IsStronglyCocartesian.fac π v χw _ _
  have hl₁' : ψ₁ ≫ l₁ = e₂' ≫ ψ₁' := by
    have : π.IsHomLift g' (ψ₁ ≫ l₁) := isHomLift_comp_of_id_right ψ₁ l₁
    have : π.IsHomLift g' (e₂' ≫ ψ₁') := isHomLift_comp_of_id_left e₂' ψ₁'
    refine IsStronglyCocartesian.ext π w χm g' ?_
    rw [reassoc_of% hψ₁, hl₁, reassoc_of% he₂', hψχ, reassoc_of% hl']
  have he₁' : e' ≫ l₁ = e₁ := by
    have : π.IsHomLift (𝟙 T') (e' ≫ l₁) := isHomLift_id_comp e' l₁
    refine IsStronglyCocartesian.ext π v χc (𝟙 T') ?_
    rw [reassoc_of% he'', hl₁, he', Category.assoc]
  have hres := hright.comp hπ hleft ψ₁' l₁ hl₁'
  rwa [hψ₁', he₁'] at hres

/-- To preserve universal arrows it suffices that for each object some universal pair out of it
and some transports of that pair are universal. -/
theorem PreservesUniversalAlong.of_exists {R S R' S' : 𝒮} {f : R ⟶ S} {u : R ⟶ R'} {v : S ⟶ S'}
    {f' : R' ⟶ S'}
    (h : ∀ c : 𝒳, π.obj c = S → ∃ (a b a₁ b₁ c₁ : 𝒳) (φ : a ⟶ b) (e : c ⟶ b) (χa : a ⟶ a₁)
      (χb : b ⟶ b₁) (χc : c ⟶ c₁) (φ₁ : a₁ ⟶ b₁) (e₁ : c₁ ⟶ b₁), π.IsUniversalAlong f φ e ∧
        π.IsStronglyCocartesian u χa ∧ π.IsStronglyCocartesian v χb ∧
        π.IsStronglyCocartesian v χc ∧ φ ≫ χb = χa ≫ φ₁ ∧ χc ≫ e₁ = e ≫ χb ∧
        π.IsUniversalAlong f' φ₁ e₁) :
    π.PreservesUniversalAlong f u v f' := by
  intro a₀ b₀ c φ₀ e₀ h₀ a₂ b₂ c₂ χa₀ χb₀ χc₀ φ₂ e₂ hχa₀ hχb₀ hχc₀ hφ₂ he₂ hsq₀ hc₀
  obtain ⟨a, b, a₁, b₁, c₁, φ, e, χa, χb, χc, φ₁, e₁, hφ, hχa, hχb, hχc, hsq, hc, h₁⟩ := h c (by
    have := h₀.isHomLift
    exact IsHomLift.domain_eq π (𝟙 S) e₀)
  obtain ⟨i, j, hi, hj, hij, hej⟩ := hφ.exists_iso h₀
  have := h₁.isStronglyCocartesian
  have := h₁.isHomLift
  have : π.IsStronglyCocartesian (𝟙 R ≫ u) (i.hom ≫ χa₀) := inferInstance
  rw [Category.id_comp] at this
  have : π.IsStronglyCocartesian (𝟙 S ≫ v) (j.hom ≫ χb₀) := inferInstance
  rw [Category.id_comp] at this
  obtain ⟨α, hα, hα'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := u) χa (i.hom ≫ χa₀)
  obtain ⟨β, hβ, hβ'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := v) χb (j.hom ≫ χb₀)
  obtain ⟨γ, hγ, hγ'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := v) χc χc₀
  have : π.IsHomLift f' (φ₁ ≫ β.hom) := isHomLift_comp_of_id_right _ _
  have : π.IsHomLift f' (α.hom ≫ φ₂) := isHomLift_comp_of_id_left _ _
  have h₁₂ : φ₁ ≫ β.hom = α.hom ≫ φ₂ := IsStronglyCocartesian.ext π u χa f' (by
    rw [← reassoc_of% hsq, hβ', reassoc_of% hij, hsq₀, reassoc_of% hα'])
  have : π.IsHomLift (𝟙 S') (e₁ ≫ β.hom) := isHomLift_id_comp _ _
  have : π.IsHomLift (𝟙 S') (γ.hom ≫ e₂) := isHomLift_id_comp _ _
  have he₁₂ : e₁ ≫ β.hom = γ.hom ≫ e₂ := IsStronglyCocartesian.ext π v χc (𝟙 S') (by
    rw [reassoc_of% hc, hβ', reassoc_of% hej, ← hc₀, reassoc_of% hγ'])
  have : π.IsHomLift (𝟙 S') γ.symm.hom := IsHomLift.lift_id_inv π S' γ
  have hres := (h₁.of_iso α β h₁₂).of_iso_left γ.symm
  rwa [he₁₂, Iso.symm_hom, γ.inv_hom_id_assoc] at hres

/-- An arrow universal along an identity is invertible. -/
theorem IsUniversalAlong.isIso {a b c : 𝒳} {φ : a ⟶ b} {e : c ⟶ b}
    (h : π.IsUniversalAlong (𝟙 R) φ e) : IsIso e := by
  have := h.isStronglyCocartesian
  have := h.isHomLift
  have : IsIso φ := IsStronglyCocartesian.isIso_of_base_isIso π (𝟙 R) φ
  have hc : π.IsHomLift (𝟙 R) (𝟙 c) := IsHomLift.id (IsHomLift.domain_eq π (𝟙 R) e)
  obtain ⟨n, ⟨hn, r, hr, hr₁, hr₂⟩, -⟩ :=
    h.existsUnique (𝟙 c) (IsStronglyCocartesian.of_isIso π (𝟙 R) (𝟙 c)) (𝟙 c) hc
  have : π.IsHomLift (𝟙 R) (e ≫ CategoryTheory.inv φ) := isHomLift_id_comp e _
  have hre := (h.eq_id (n ≫ e ≫ CategoryTheory.inv φ) (r ≫ e) (isHomLift_id_comp n _)
    (isHomLift_id_comp r e)
    (by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, reassoc_of% hr₁])
    (by rw [reassoc_of% hr₂])).2
  exact ⟨r, hr₂, hre⟩

/-- An invertible arrow over an identity is universal along it. -/
theorem isUniversalAlong_id {a b c : 𝒳} (φ : a ⟶ b) (e : c ⟶ b)
    [π.IsStronglyCocartesian (𝟙 R) φ] [π.IsHomLift (𝟙 R) e] [IsIso e] :
    π.IsUniversalAlong (𝟙 R) φ e := by
  refine ⟨inferInstance, inferInstance, fun a' b' φ' hφ' k hk => ?_⟩
  have : IsIso φ' := IsStronglyCocartesian.isIso_of_base_isIso π (𝟙 R) φ'
  have : π.IsHomLift (𝟙 R) (CategoryTheory.inv e ≫ k) := isHomLift_id_comp _ _
  have : π.IsHomLift (𝟙 R) ((CategoryTheory.inv e ≫ k) ≫ CategoryTheory.inv φ') :=
    isHomLift_id_comp _ _
  refine ⟨φ ≫ (CategoryTheory.inv e ≫ k) ≫ CategoryTheory.inv φ',
    ⟨isHomLift_id_comp φ _, CategoryTheory.inv e ≫ k, inferInstance, ?_, ?_⟩,
    fun n ⟨_, l, _, hl, hl'⟩ => ?_⟩
  · simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rw [IsIso.hom_inv_id_assoc]
  · rw [show CategoryTheory.inv e ≫ k = l by rw [← hl', IsIso.inv_hom_id_assoc], ← Category.assoc,
      hl,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- A square whose horizontal sides are identities preserves universal arrows. -/
theorem preservesUniversalAlong_id (u : R ⟶ R') :
    π.PreservesUniversalAlong (𝟙 R) u u (𝟙 R') := by
  intro a b c φ e h a₁ b₁ c₁ χa χb χc φ₁ e₁ hχa hχb hχc hφ₁ he₁ hsq he
  have := h.isHomLift
  have := h.isIso
  have : π.IsHomLift u (CategoryTheory.inv e ≫ χc) := isHomLift_comp_of_id_left _ χc
  let r : b₁ ⟶ c₁ := IsStronglyCocartesian.map π u χb (g := 𝟙 R') (Category.comp_id u).symm
    (CategoryTheory.inv e ≫ χc)
  have hr : χb ≫ r = CategoryTheory.inv e ≫ χc := IsStronglyCocartesian.fac π u χb _ _
  have hc : π.IsHomLift (𝟙 R') (𝟙 c₁) := IsHomLift.id (IsHomLift.codomain_eq π u χc)
  have hb : π.IsHomLift (𝟙 R') (𝟙 b₁) := IsHomLift.id (IsHomLift.codomain_eq π u χb)
  have : π.IsHomLift (𝟙 R') (e₁ ≫ r) := isHomLift_id_comp e₁ r
  have : π.IsHomLift (𝟙 R') (r ≫ e₁) := isHomLift_id_comp r e₁
  have : IsIso e₁ := by
    refine ⟨r, IsStronglyCocartesian.ext π u χc (𝟙 R') ?_,
      IsStronglyCocartesian.ext π u χb (𝟙 R') ?_⟩
    · rw [reassoc_of% he, hr, IsIso.hom_inv_id_assoc, Category.comp_id]
    · rw [reassoc_of% hr, he, IsIso.inv_hom_id_assoc, Category.comp_id]
  exact isUniversalAlong_id φ₁ e₁

end CategoryTheory.Functor
