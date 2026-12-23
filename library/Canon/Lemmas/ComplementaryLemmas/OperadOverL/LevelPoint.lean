import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Level
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels

/-!
# Points of spectra and functions of several points

A point of a spectrum is taken together with its level. Suspension and desuspension take given
points to further points, the points that they generate. Functions of several points that are based
and compatible with the structure maps along a linear isometry are equal on these points when they
are equal on the given ones.

## Main definitions

* `ComplementaryLemmas.LevelPoint`: the points of a prespectrum, with their levels.
* `ComplementaryLemmas.LevelPoint.IsShift`: the relation `q = p + a` between points.
* `ComplementaryLemmas.LevelPoint.Span`: the points that given points generate.
* `ComplementaryLemmas.LevelPoint.IsMulti`: functions of several points along a linear isometry.

## Main results

* `ComplementaryLemmas.LevelPoint.Span.pi_induction`, `ComplementaryLemmas.LevelPoint.IsMulti.eq_of_span`
* `ComplementaryLemmas.LevelPoint.IsMulti.comp`, `ComplementaryLemmas.LevelPoint.IsMulti.perm`: composition and
  permutation of variables.
* `ComplementaryLemmas.LevelPoint.hom_ext_of_span`: maps of spectra that are equal on points that generate
  are equal.
-/

universe u v v' v''

open CategoryTheory CoordinateFree OnePoint Topology
open ComplementaryLemmas.FunctionSpectrum (mem_piLevel mem_piLevel_orthogonal piLevel_mono)
open CoordinateFree.IndexingSet (mapIsometry piLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The points of a prespectrum, with their levels. -/
abbrev LevelPoint (X : Prespectrum.{u, v} (allLevels U)) : Type (max u v) := Σ V, X.space V

namespace LevelPoint

section IsShift

variable {X : Prespectrum.{u, v} (allLevels U)} {p q r : LevelPoint X} {a b : U}

/-- The relation `q = p + a`: the point `q` is the image of `p` under the structure map at `a`. -/
def IsShift (p : LevelPoint X) (a : U) (q : LevelPoint X) : Prop :=
  ∃ (h : p.1.1 ≤ q.1.1) (ha : a ∈ q.1.1 ⊓ p.1.1ᗮ),
    X.structureMap p.1 q.1 h (p.2, OnePoint.some ⟨a, ha⟩) = q.2

theorem IsShift.refl (p : LevelPoint X) : IsShift p 0 p :=
  ⟨le_rfl, zero_mem _, X.structureMap_self p.1 p.2⟩

theorem IsShift.trans (h : IsShift p a q) (h' : IsShift q b r) : IsShift p (a + b) r := by
  obtain ⟨V, x⟩ := p
  obtain ⟨V', y⟩ := q
  obtain ⟨V'', z⟩ := r
  obtain ⟨h, ha, rfl⟩ : ∃ (h : V.1 ≤ V'.1) (ha : a ∈ V'.1 ⊓ V.1ᗮ),
    X.structureMap V V' h (x, OnePoint.some ⟨a, ha⟩) = y := h
  obtain ⟨h', hb, rfl⟩ : ∃ (h : V'.1 ≤ V''.1) (hb : b ∈ V''.1 ⊓ V'.1ᗮ),
    X.structureMap V' V'' h (_, OnePoint.some ⟨b, hb⟩) = z := h'
  exact ⟨h.trans h', ⟨add_mem (h' ha.1) hb.1, add_mem ha.2 (Submodule.orthogonal_le h hb.2)⟩,
    (X.structureMap_trans V V' V'' h h' x ⟨a, ha⟩ ⟨b, hb⟩).symm⟩

/-- The point `p + a` at a given level is unique. -/
theorem IsShift.eq (h : IsShift p a q) (h' : IsShift p a r) (e : q.1 = r.1) : q = r := by
  obtain ⟨V, x⟩ := q
  obtain ⟨V', y⟩ := r
  obtain rfl : V = V' := e
  obtain ⟨_, _, e⟩ := h
  obtain ⟨_, _, e'⟩ := h'
  exact congrArg (Sigma.mk V) (e.symm.trans e')

/-- A shift within a level is trivial. -/
theorem IsShift.eq_self (h : IsShift p a q) (e : q.1 = p.1) : q = p := by
  obtain rfl : a = 0 := by
    obtain ⟨_, ha, _⟩ := h
    rw [e] at ha
    exact inner_self_eq_zero (𝕜 := ℝ).1 (ha.2 a ha.1)
  exact h.eq (IsShift.refl p) e

/-- Base points at one level are equal. -/
theorem eq_of_base (e : p.1 = q.1) (hp : p.2 = X.base p.1) (hq : q.2 = X.base q.1) : p = q := by
  obtain ⟨L, z⟩ := p
  obtain ⟨L', z'⟩ := q
  obtain rfl : L = L' := e
  exact congrArg (Sigma.mk L) (hp.trans hq.symm)

/-- Points of a spectrum at one level are equal if their images under all structure maps to a larger
level are. -/
theorem eq_of_shift {Y : Spectrum.{u, v} (allLevels U)} {p p' : LevelPoint Y.obj} (e : p.1 = p'.1)
    {M : allLevels U} (hM : p.1.1 ≤ M.1)
    (h : ∀ b ∈ M.1 ⊓ p.1.1ᗮ, ∃ q, q.1 = M ∧ IsShift p b q ∧ IsShift p' b q) : p = p' := by
  obtain ⟨L, z⟩ := p
  obtain ⟨L', z'⟩ := p'
  obtain rfl : L = L' := e
  refine congrArg (Sigma.mk L) ((Y.property L M hM).injective (Subtype.ext (ContinuousMap.ext
    fun b => ?_)))
  change Y.obj.structureMap L M hM (z, b) = Y.obj.structureMap L M hM (z', b)
  induction b using OnePoint.rec with
  | infty => rw [Y.obj.structureMap_infty, Y.obj.structureMap_infty]
  | coe b =>
    obtain ⟨⟨M', y⟩, hq, ⟨_, _, e⟩, ⟨_, _, e'⟩⟩ := h b b.2
    obtain rfl : M' = M := hq
    exact e.trans e'.symm

/-- A point at a level equal to its own. -/
theorem mk_structureMap_zero (p : LevelPoint X) {W : allLevels U} (h : p.1.1 = W.1) :
    (⟨W, X.structureMap p.1 W h.le (p.2, OnePoint.some 0)⟩ : LevelPoint X) = p :=
  IsShift.eq (p := p) (a := 0) ⟨h.le, zero_mem _, rfl⟩ (IsShift.refl p) (Subtype.ext h.symm)

end IsShift

section Map

variable {X Y : Prespectrum.{u, v} (allLevels U)} {Z : Prespectrum.{u, v} (allLevels E)}

/-- A map of prespectra on points. -/
def map (f : X ⟶ Y) (p : LevelPoint X) : LevelPoint Y := ⟨p.1, f.map p.1 p.2⟩

theorem IsShift.map (f : X ⟶ Y) {p q : LevelPoint X} {a : U} (h : IsShift p a q) :
    IsShift (map f p) a (map f q) := by
  obtain ⟨V, x⟩ := p
  obtain ⟨W, y⟩ := q
  obtain ⟨h, ha, rfl⟩ : ∃ (h : V.1 ≤ W.1) (ha : a ∈ W.1 ⊓ V.1ᗮ),
    X.structureMap V W h (x, OnePoint.some ⟨a, ha⟩) = y := h
  exact ⟨h, ha, (f.map_structureMap V W h (x, OnePoint.some ⟨a, ha⟩)).symm⟩

/-- A point of a prespectrum pulled back along an isometry, as a point of the prespectrum. -/
def push (i : U →ₗᵢ[ℝ] E) (p : LevelPoint (Z.pullback i)) : LevelPoint Z := ⟨mapIsometry i p.1, p.2⟩

theorem IsShift.push (i : U →ₗᵢ[ℝ] E) {p q : LevelPoint (Z.pullback i)} {a : U}
    (h : IsShift p a q) : IsShift (push i p) (i a) (push i q) := by
  obtain ⟨h, ha, e⟩ := h
  refine ⟨Submodule.map_mono h, ⟨Submodule.mem_map_of_mem ha.1, ?_⟩, e⟩
  rintro _ ⟨b, hb, rfl⟩
  exact (i.inner_map_map b a).trans (ha.2 b hb)

end Map

/-- The points that the points with the property `B` generate under suspension and desuspension. -/
inductive Span {X : Prespectrum.{u, v} (allLevels U)} (B : LevelPoint X → Prop) :
    LevelPoint X → Prop
  | of {p : LevelPoint X} (h : B p) : Span B p
  | base (V) : Span B ⟨V, X.base V⟩
  | push {p q : LevelPoint X} {a : U} (h : IsShift p a q) (hp : Span B p) : Span B q
  | lift {p : LevelPoint X} {W} (h : p.1.1 ≤ W.1)
      (hp : ∀ a q, q.1 = W → IsShift p a q → Span B q) : Span B p

section Part

theorem Span.structureMap {X : Prespectrum.{u, v} (allLevels U)} {B : LevelPoint X → Prop} {V W}
    {x : X.space V} (hx : Span B ⟨V, x⟩) (h : V.1 ≤ W.1) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    Span B ⟨W, X.structureMap V W h (x, a)⟩ := by
  induction a using OnePoint.rec with
  | infty =>
    rw [X.structureMap_infty]
    exact .base W
  | coe a =>
    have ha : IsShift (X := X) ⟨V, x⟩ a ⟨W, X.structureMap V W h (x, OnePoint.some a)⟩ :=
      ⟨h, a.2, rfl⟩
    exact .push ha hx

theorem Span.of_structureMap {X : Prespectrum.{u, v} (allLevels U)} {B : LevelPoint X → Prop} {V W}
    {x : X.space V} (h : V.1 ≤ W.1) (hx : ∀ a, Span B ⟨W, X.structureMap V W h (x, a)⟩) :
    Span B ⟨V, x⟩ := by
  refine .lift h fun a q hq ha => ?_
  obtain ⟨W', y⟩ := q
  obtain rfl : W' = W := hq
  obtain ⟨_, ha, rfl⟩ : ∃ (h : V.1 ≤ W'.1) (ha : a ∈ W'.1 ⊓ V.1ᗮ),
    X.structureMap V W' h (x, OnePoint.some ⟨a, ha⟩) = y := ha
  exact hx _

variable {X : Spectrum.{u, v} (allLevels U)} (B : LevelPoint X.obj → Prop)

/-- The prespectrum of the generated points. -/
def spanObj : Prespectrum.{u, v} (allLevels U) where
  space V := {x : X.obj.space V // Span B ⟨V, x⟩}
  base V := ⟨X.obj.base V, .base V⟩
  structureMap V W h := ⟨fun p => ⟨X.obj.structureMap V W h (p.1.1, p.2), p.1.2.structureMap h p.2⟩,
    ((X.obj.structureMap V W h).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  structureMap_base V W h a := Subtype.ext (X.obj.structureMap_base V W h a)
  structureMap_infty V W h x := Subtype.ext (X.obj.structureMap_infty V W h x.1)
  structureMap_self V x := Subtype.ext (X.obj.structureMap_self V x.1)
  structureMap_trans V₁ V₂ V₃ h₁ h₂ x a b :=
    Subtype.ext (X.obj.structureMap_trans V₁ V₂ V₃ h₁ h₂ x.1 a b)

/-- The generated points form a spectrum. -/
theorem isSpectrum_spanObj : Prespectrum.IsSpectrum (spanObj B) := by
  intro V W h
  let incl : C((spanObj B).space W, X.obj.space W) := ⟨Subtype.val, continuous_subtype_val⟩
  let J (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((spanObj B).base W)) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.obj.base W) :=
    ⟨incl.comp φ.1, congrArg Subtype.val φ.2⟩
  have hJ : IsEmbedding J :=
    .of_comp (((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val
      ((ContinuousMap.isEmbedding_postcomp incl IsEmbedding.subtypeVal).comp
        IsEmbedding.subtypeVal)
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, fun φ => ?_⟩
  · exact .of_comp ((((spanObj B).structureMap V W h).curry.continuous).subtype_mk _) hJ.continuous
      ((X.property V W h).isEmbedding.comp IsEmbedding.subtypeVal :)
  · obtain ⟨x, hx⟩ := (X.property V W h).surjective (J φ)
    have hx' a : X.obj.structureMap V W h (x, a) = (φ.1 a).1 := congrArg (fun ψ => ψ.1 a) hx
    exact ⟨⟨x, .of_structureMap h fun a => hx' a ▸ (φ.1 a).2⟩,
      Subtype.ext (ContinuousMap.ext fun a => Subtype.ext (hx' a))⟩

/-- The spectrum of the generated points. -/
def spanSpectrum : Spectrum.{u, v} (allLevels U) := ⟨spanObj B, isSpectrum_spanObj B⟩

/-- The inclusion of the generated points. -/
def spanIncl : spanSpectrum B ⟶ X :=
  ObjectProperty.homMk ⟨fun _ => ⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl,
    fun _ _ _ _ => rfl⟩

variable {B}

/-- If the inclusion of the generated points has a section, then all points are generated. -/
theorem span_of_section {f : X ⟶ spanSpectrum B} (hf : f ≫ spanIncl B = 𝟙 X)
    (p : LevelPoint X.obj) : Span B p := by
  have := (f.hom.map p.1 p.2).2
  rwa [show (f.hom.map p.1 p.2).1 = p.2 from
    congrArg (fun g : X ⟶ X => g.hom.map p.1 p.2) hf] at this

/-- Maps of spectra that are equal on points that generate are equal. -/
theorem hom_ext_of_span (hB : ∀ p, Span B p) {Y : Spectrum.{u, v} (allLevels U)} {φ ψ : X ⟶ Y}
    (h : ∀ p, B p → φ.hom.map p.1 p.2 = ψ.hom.map p.1 p.2) : φ = ψ := by
  suffices key : ∀ p, Span B p → φ.hom.map p.1 p.2 = ψ.hom.map p.1 p.2 from
    ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
      key ⟨V, x⟩ (hB _)))
  intro p hp
  induction hp with
  | of hp => exact h _ hp
  | base V => exact (φ.hom.map_base V).trans (ψ.hom.map_base V).symm
  | @push p q a ha _ ih =>
    obtain ⟨V, x⟩ := p
    obtain ⟨W, y⟩ := q
    obtain ⟨h, ha, rfl⟩ : ∃ (h : V.1 ≤ W.1) (ha : a ∈ W.1 ⊓ V.1ᗮ),
      X.obj.structureMap V W h (x, OnePoint.some ⟨a, ha⟩) = y := ha
    exact (φ.hom.map_structureMap V W h (x, OnePoint.some ⟨a, ha⟩)).trans
      ((congrArg (fun y => Y.obj.structureMap V W h (y, OnePoint.some ⟨a, ha⟩)) ih).trans
        (ψ.hom.map_structureMap V W h (x, OnePoint.some ⟨a, ha⟩)).symm)
  | @lift p W h _ ih =>
    refine (Y.property p.1 W h).injective (Subtype.ext (ContinuousMap.ext fun a => ?_))
    refine (φ.hom.map_structureMap p.1 W h (p.2, a)).symm.trans
      (Eq.trans ?_ (ψ.hom.map_structureMap p.1 W h (p.2, a)))
    induction a using OnePoint.rec with
    | infty =>
      rw [X.obj.structureMap_infty]
      exact (φ.hom.map_base W).trans (ψ.hom.map_base W).symm
    | coe a => exact ih a ⟨W, _⟩ rfl ⟨h, a.2, rfl⟩

end Part

/-- Induction on several generated points. -/
theorem Span.pi_induction {n : ℕ} {X : Fin n → Prespectrum.{u, v} (allLevels U)}
    {B : ∀ i, LevelPoint (X i) → Prop} {Q : (∀ i, LevelPoint (X i)) → Prop}
    (of : ∀ p, (∀ i, B i (p i)) → Q p)
    (base : ∀ p i, (p i).2 = (X i).base (p i).1 → Q p)
    (push : ∀ p (a : Fin n → U) q, (∀ i, IsShift (p i) (a i) (q i)) → Q p → Q q)
    (lift : ∀ p (W : Fin n → allLevels U), (∀ i, (p i).1.1 ≤ (W i).1) →
      (∀ (a : Fin n → U) q, (∀ i, (q i).1 = W i) → (∀ i, IsShift (p i) (a i) (q i)) → Q q) → Q p)
    (p) (hp : ∀ i, Span (B i) (p i)) : Q p := by
  classical
  suffices key : ∀ (s : Finset (Fin n)) p, (∀ i ∈ s, Span (B i) (p i)) → (∀ i ∉ s, B i (p i)) →
      Q p from key Finset.univ p (fun i _ => hp i) fun i hi => absurd (Finset.mem_univ i) hi
  clear hp p
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun p _ hp => of p fun i => hp i (Finset.notMem_empty i)
  | insert k s hk ih =>
    intro p hp hp'
    suffices key : ∀ r, Span (B k) r → Q (Function.update p k r) by
      simpa using key (p k) (hp k (Finset.mem_insert_self k s))
    intro r hr
    induction hr with
    | @of r h =>
      refine ih _ (fun i hi => ?_) fun i hi => ?_
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
        exact hp i (Finset.mem_insert_of_mem hi)
      · obtain rfl | hik := eq_or_ne i k
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hik]
          exact hp' i fun h' => (Finset.mem_insert.1 h').elim hik hi
    | base V => exact base _ k (by rw [Function.update_self])
    | @push r r' a h _ ih' =>
      refine push _ (Pi.single (M := fun _ => U) k a) _ (fun i => ?_) ih'
      obtain rfl | hik := eq_or_ne i k
      · simpa using h
      · simpa [hik] using IsShift.refl (p i)
    | @lift r W h _ ih' =>
      refine lift _ (fun i => (Function.update p k ⟨W, (X k).base W⟩ i).1) (fun i => ?_)
        fun a q hq haq => ?_
      · obtain rfl | hik := eq_or_ne i k
        · simpa using h
        · simp [hik]
      · have hqk : q = Function.update p k (q k) := by
          refine funext fun i => ?_
          obtain rfl | hik := eq_or_ne i k
          · rw [Function.update_self]
          · have h1 := hq i
            have h2 := haq i
            rw [Function.update_of_ne hik] at h1 h2 ⊢
            exact h2.eq_self h1
        rw [hqk]
        have h1 := hq k
        have h2 := haq k
        rw [Function.update_self] at h1 h2
        exact ih' (a k) (q k) h1 h2

section IsMulti

variable {n : ℕ} {X : Fin n → Prespectrum.{u, v} (allLevels U)}
  {Y : Prespectrum.{u, v'} (allLevels E)} {ξ : PiLp 2 (fun _ : Fin n => U) →ₗᵢ[ℝ] E}

/-- A function of `n` points of prespectra over `U` with values in a prespectrum over `E` that is
based in each variable and compatible with the structure maps along a linear isometry
`ξ : Uⁿ → E`. -/
structure IsMulti (ξ : PiLp 2 (fun _ : Fin n => U) →ₗᵢ[ℝ] E)
    (F : (∀ i, LevelPoint (X i)) → LevelPoint Y) : Prop where
  level : ∀ p, (F p).1 = mapIsometry ξ (piLevel fun i => (p i).1)
  base : ∀ p i, (p i).2 = (X i).base (p i).1 → (F p).2 = Y.base (F p).1
  shift : ∀ p (a : Fin n → U) q, (∀ i, IsShift (p i) (a i) (q i)) →
    IsShift (F p) (ξ (toLp 2 a)) (F q)

theorem IsMulti.exists_mk {F : (∀ i, LevelPoint (X i)) → LevelPoint Y} (hF : IsMulti ξ F)
    {V : Fin n → allLevels U} {W : allLevels E} (hW : W.1 = (mapIsometry ξ (piLevel V)).1)
    (x : ∀ i, (X i).space (V i)) : ∃ y, F (fun i => ⟨V i, x i⟩) = ⟨W, y⟩ := by
  have h := (congrArg Subtype.val (hF.level fun i => ⟨V i, x i⟩)).trans hW.symm
  exact ⟨_, (mk_structureMap_zero _ h).symm⟩

/-- The vectors of the complement of an image of levels in a larger one. -/
theorem exists_of_mem_complement {V W : Fin n → allLevels U} {b : E}
    (hb : b ∈ (mapIsometry ξ (piLevel W)).1 ⊓ (mapIsometry ξ (piLevel V)).1ᗮ) :
    ∃ a : Fin n → U, (∀ i, a i ∈ (W i).1 ⊓ (V i).1ᗮ) ∧ ξ (toLp 2 a) = b := by
  obtain ⟨⟨a, ha, rfl⟩, hb⟩ := hb
  refine ⟨a, fun i => ⟨mem_piLevel.1 ha i, ?_⟩, rfl⟩
  refine mem_piLevel_orthogonal.1 (fun v hv => ?_) i
  exact (ξ.inner_map_map v a).symm.trans (hb _ (Submodule.mem_map_of_mem hv))

/-- Functions of several points along one linear isometry are equal on the generated points when
they are equal on the points that generate. -/
theorem IsMulti.eq_of_span {Y : Spectrum.{u, v'} (allLevels E)}
    {F G : (∀ i, LevelPoint (X i)) → LevelPoint Y.obj} (hF : IsMulti ξ F) (hG : IsMulti ξ G)
    {B : ∀ i, LevelPoint (X i) → Prop} (h : ∀ p, (∀ i, B i (p i)) → F p = G p) {p}
    (hp : ∀ i, Span (B i) (p i)) : F p = G p := by
  have hl p : (F p).1 = (G p).1 := (hF.level p).trans (hG.level p).symm
  refine Span.pi_induction (Q := fun p => F p = G p) h
    (fun p i hi => eq_of_base (hl p) (hF.base p i hi) (hG.base p i hi))
    (fun p a q ha hp => (hF.shift p a q ha).eq (hp ▸ hG.shift p a q ha) (hl q))
    (fun p W hW hp => ?_) p hp
  have hM : (F p).1.1 ≤ (mapIsometry ξ (piLevel W)).1 :=
    hF.level p ▸ Submodule.map_mono (piLevel_mono hW)
  refine eq_of_shift (hl p) hM fun b hb => ?_
  rw [hF.level] at hb
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_complement hb
  let q i : LevelPoint (X i) :=
    ⟨W i, (X i).structureMap (p i).1 (W i) (hW i) ((p i).2, OnePoint.some ⟨a i, ha i⟩)⟩
  have hq i : IsShift (p i) (a i) (q i) := ⟨hW i, ha i, rfl⟩
  exact ⟨F q, hF.level q, hF.shift p a q hq, hp a q (fun _ => rfl) hq ▸ hG.shift p a q hq⟩

/-- Points that generate and their images. -/
theorem IsMulti.span {F : (∀ i, LevelPoint (X i)) → LevelPoint Y} (hF : IsMulti ξ F)
    {B : ∀ i, LevelPoint (X i) → Prop} {D : LevelPoint Y → Prop}
    (h : ∀ p, (∀ i, B i (p i)) → Span D (F p)) {p} (hp : ∀ i, Span (B i) (p i)) : Span D (F p) := by
  refine Span.pi_induction (Q := fun p => Span D (F p)) h (fun p i hi => ?_)
    (fun p a q ha hp => hp.push (hF.shift p a q ha)) (fun p W hW hp => ?_) p hp
  · have := Span.base (B := D) (F p).1
    rwa [← hF.base p i hi] at this
  · have hM : (F p).1.1 ≤ (mapIsometry ξ (piLevel W)).1 :=
      hF.level p ▸ Submodule.map_mono (piLevel_mono hW)
    refine Span.lift hM fun b r hr hb => ?_
    obtain ⟨a, ha, rfl⟩ : ∃ a : Fin n → U, (∀ i, a i ∈ (W i).1 ⊓ (p i).1.1ᗮ) ∧
        ξ (toLp 2 a) = b := by
      obtain ⟨-, hb, -⟩ := hb
      rw [hr, hF.level] at hb
      exact exists_of_mem_complement hb
    let q i : LevelPoint (X i) :=
      ⟨W i, (X i).structureMap (p i).1 (W i) (hW i) ((p i).2, OnePoint.some ⟨a i, ha i⟩)⟩
    have hq i : IsShift (p i) (a i) (q i) := ⟨hW i, ha i, rfl⟩
    rw [hb.eq (hF.shift p a q hq) (hr.trans (hF.level q).symm)]
    exact hp a q (fun _ => rfl) hq

end IsMulti

section Operations

/-- The image of levels under a composite of sums of isometries. -/
theorem mapIsometry_comp {k : ℕ} {js : Fin k → ℕ} {ξ : PiLp 2 (fun _ : Fin k => U) →ₗᵢ[ℝ] E}
    {ζ : ∀ i, PiLp 2 (fun _ : Fin (js i) => U) →ₗᵢ[ℝ] U}
    {κ : PiLp 2 (fun _ : Fin (∑ i, js i) => U) →ₗᵢ[ℝ] E}
    (hκ : ∀ x, κ x = ξ (toLp 2 fun i => ζ i (toLp 2 fun l => x (finSigmaFinEquiv ⟨i, l⟩))))
    (V : Fin (∑ i, js i) → allLevels U) : mapIsometry κ (piLevel V) =
      mapIsometry ξ (piLevel fun i => mapIsometry (ζ i) (piLevel fun l =>
        V (finSigmaFinEquiv ⟨i, l⟩))) := by
  refine Subtype.ext (le_antisymm ?_ ?_)
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, mem_piLevel.2 fun i => ⟨_, mem_piLevel.2 fun l => mem_piLevel.1 hc _, rfl⟩,
      (hκ c).symm⟩
  · rintro _ ⟨c, hc, rfl⟩
    choose b hb hbc using mem_piLevel.1 hc
    refine ⟨toLp 2 fun m => b (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2,
      mem_piLevel.2 fun m => ?_, (hκ _).trans (congrArg ξ (PiLp.ext fun i => ?_))⟩
    · have := mem_piLevel.1 (hb (finSigmaFinEquiv.symm m).1) (finSigmaFinEquiv.symm m).2
      rwa [Sigma.eta, Equiv.apply_symm_apply] at this
    · refine Eq.trans (congrArg (ζ i) (PiLp.ext fun l => ?_)) (hbc i)
      exact congrArg (fun s : Σ i, Fin (js i) => b s.1 s.2)
        (finSigmaFinEquiv.symm_apply_apply ⟨i, l⟩)

/-- The image of permuted levels. -/
theorem mapIsometry_perm {n : ℕ} {ξ ξ' : PiLp 2 (fun _ : Fin n => U) →ₗᵢ[ℝ] E}
    (σ : Equiv.Perm (Fin n))
    (h : ∀ a : PiLp 2 fun _ : Fin n => U, ξ' (toLp 2 fun i => a (σ i)) = ξ a)
    (V : Fin n → allLevels U) :
    mapIsometry ξ' (piLevel fun i => V (σ i)) = mapIsometry ξ (piLevel V) := by
  refine Subtype.ext (le_antisymm ?_ ?_)
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨toLp 2 fun i => c (σ.symm i), mem_piLevel.2 fun i => ?_, ?_⟩
    · have := mem_piLevel.1 hc (σ.symm i)
      rwa [Equiv.apply_symm_apply] at this
    · refine (h _).symm.trans (congrArg ξ' (PiLp.ext fun i => ?_))
      exact congrArg c (σ.symm_apply_apply i)
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, mem_piLevel.2 fun i => mem_piLevel.1 hc (σ i), h c⟩

variable {X : Prespectrum.{u, v} (allLevels U)}

/-- Composition of functions of several points. -/
theorem IsMulti.comp {Y : Prespectrum.{u, v'} (allLevels U)}
    {Z : Prespectrum.{u, v''} (allLevels E)} {k : ℕ} {js : Fin k → ℕ}
    {ξ : PiLp 2 (fun _ : Fin k => U) →ₗᵢ[ℝ] E}
    {ζ : ∀ i, PiLp 2 (fun _ : Fin (js i) => U) →ₗᵢ[ℝ] U}
    {κ : PiLp 2 (fun _ : Fin (∑ i, js i) => U) →ₗᵢ[ℝ] E}
    (hκ : ∀ x, κ x = ξ (toLp 2 fun i => ζ i (toLp 2 fun l => x (finSigmaFinEquiv ⟨i, l⟩))))
    {F : (Fin k → LevelPoint Y) → LevelPoint Z} (hF : IsMulti ξ F)
    {G : ∀ i, (Fin (js i) → LevelPoint X) → LevelPoint Y} (hG : ∀ i, IsMulti (ζ i) (G i)) :
    IsMulti κ fun p : Fin (∑ i, js i) → LevelPoint X =>
      F fun i => G i fun l => p (finSigmaFinEquiv ⟨i, l⟩) where
  level p := (hF.level _).trans ((congrArg (fun V => mapIsometry ξ (piLevel V))
    (funext fun i => (hG i).level _)).trans (mapIsometry_comp hκ fun m => (p m).1).symm)
  base p m hm := by
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
    exact hF.base _ i ((hG i).base _ l hm)
  shift p a q h := by
    rw [hκ]
    exact hF.shift _ _ _ fun i => (hG i).shift _ _ _ fun l => h _

/-- Permutation of the variables. -/
theorem IsMulti.perm {Y : Prespectrum.{u, v'} (allLevels E)} {n : ℕ}
    {ξ ξ' : PiLp 2 (fun _ : Fin n => U) →ₗᵢ[ℝ] E} (σ : Equiv.Perm (Fin n))
    (h : ∀ a : PiLp 2 fun _ : Fin n => U, ξ' (toLp 2 fun i => a (σ i)) = ξ a)
    {F : (Fin n → LevelPoint X) → LevelPoint Y} (hF : IsMulti ξ' F) :
    IsMulti ξ fun p : Fin n → LevelPoint X => F fun i => p (σ i) where
  level p := (hF.level _).trans (mapIsometry_perm σ h fun i => (p i).1)
  base p i hi := hF.base _ (σ.symm i) (by rwa [Equiv.apply_symm_apply])
  shift p a q hp := by
    rw [← h]
    exact hF.shift _ _ _ fun i => hp (σ i)

end Operations

end LevelPoint

end ComplementaryLemmas
