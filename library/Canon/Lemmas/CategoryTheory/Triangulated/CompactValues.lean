import Canon.Lemmas.CategoryTheory.Triangulated.CharacterDual
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Objects which are values of compact objects

Let `c : C ⥤ B` be a triangulated functor with a left adjoint `e`, where `B` has objects with
resolutions by objects `P` such that `e P` is compact.  When is such an object a direct summand of
the value of `c` at a compact object?  This holds for `c N` if the object `N` is close to a compact
object on each of a family of parts of `C`, and if there are few maps from it to the character duals
of the objects `e P`.

## Main definitions

* `CategoryTheory.Triangulated.HasResolutions`, `CategoryTheory.Triangulated.HasCoresolutions`:
  resolutions to the left and to the right.
* `CategoryTheory.Triangulated.HasApproximations`: approximation by compact objects on parts.

## Main results

* `CategoryTheory.Triangulated.exists_retract_of_hasApproximations`: values of compact objects.
* `CategoryTheory.Triangulated.hasApproximations_of_hasCoresolutions`: approximations of the values
  of a right adjoint of `c`.
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick Opposite
open scoped ZeroObject

section Resolution

variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- Every object of `R` in degrees at most `n` receives a map from a shift of an object of `V` whose
cone is in `R` and in lower degrees. -/
def HasResolutions (t : TStructure B) (V R : ObjectProperty B) : Prop :=
  ∀ ⦃M : B⦄ ⦃n : ℤ⦄, R M → t.le n M → ∃ (P M' : B) (f : P⟦-n⟧ ⟶ M) (g : M ⟶ M')
    (h : M' ⟶ (P⟦-n⟧)⟦(1 : ℤ)⟧), V P ∧ R M' ∧ t.le (n - 1) M' ∧ Triangle.mk f g h ∈ distTriang B

variable {t : TStructure B} {V R : ObjectProperty B}

/-- Finite pieces of resolutions. -/
theorem HasResolutions.exists_cone [IsTriangulated B] (h : HasResolutions t V R)
    (Φ : ObjectProperty B) [Φ.IsClosedUnderIsomorphisms] [Φ.IsTriangulatedClosed₂] [Φ.ContainsZero]
    {n : ℤ} (hΦ : ∀ P, V P → ∀ i : ℤ, -n < i → Φ (P⟦i⟧)) {M : B} (hM : R M) (hn : t.le n M)
    (r : ℕ) :
    ∃ (M' Q : B) (g : M ⟶ M') (q : M' ⟶ Q) (w : Q ⟶ M⟦(1 : ℤ)⟧), R M' ∧ t.le (n - r) M' ∧ Φ Q ∧
      Triangle.mk g q w ∈ distTriang B := by
  induction r with
  | zero => exact ⟨M, 0, 𝟙 M, 0, 0, hM, by simpa using hn, Φ.prop_zero,
      contractible_distinguished M⟩
  | succ r ih =>
    obtain ⟨M', Q, g, q, w, hM', hr, hQ, hT⟩ := ih
    obtain ⟨P, M'', f, g', h', hP, hM'', hr', hT'⟩ := h hM' hr
    obtain ⟨Q', q', w', hT''⟩ := distinguished_cocone_triangle (g ≫ g')
    refine ⟨M'', Q', g ≫ g', q', w', hM'', by convert hr' using 1; push_cast; ring, ?_, hT''⟩
    exact Φ.ext_of_isTriangulatedClosed₂ _
      (someOctahedron rfl hT (rot_of_distTriang _ hT') hT'').mem hQ
      (Φ.prop_of_iso ((shiftFunctorAdd' B (-(n - r)) 1 (1 - (n - r)) (by ring)).app P)
        (hΦ P hP _ (by lia)))

end Resolution

section Engine

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object `N` *can be approximated* on the parts `j l` of a category: every truncation of `N` is
there a summand of a compact object, and has no maps to the duals of the objects of `A` in high
degrees, independently of the part. -/
def HasApproximations {L : Type*} {D : L → Type*} [∀ l, Category* (D l)] [∀ l, Preadditive (D l)]
    (j : ∀ l, C ⥤ D l) (s : TStructure C) (A : ObjectProperty C) (N : C) : Prop :=
  ∃ i₀ : ℤ, ∀ l (b : ℤ), ∃ (X K Z : C) (ξ : X ⟶ N) (p : N ⟶ Z) (q : Z ⟶ X⟦(1 : ℤ)⟧) (κ : K ⟶ X)
    (σ : (j l).obj X ⟶ (j l).obj K), s.ge b Z ∧ Triangle.mk ξ p q ∈ distTriang C ∧
      factorsFiniteSums.{w} C K ∧ σ ≫ (j l).map κ = 𝟙 _ ∧
      ∀ E, A E → ∀ (T : C) (ε : (E ⟶ T) →+ AddCircle (1 : ℚ)), IsCharacterDual ε → ∀ i : ℤ, i₀ ≤ i →
        ∀ u : (j l).obj X ⟶ (j l).obj (T⟦i⟧), u = 0

variable [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C] {ι : Type w} (G : ι → C)
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [IsTriangulated B]
  {e : B ⥤ C} [e.CommShift ℤ] [e.IsTriangulated] {c : C ⥤ B} [c.CommShift ℤ] [c.IsTriangulated]
  (adj : e ⊣ c) {s : TStructure C} {t : TStructure B} {V R : ObjectProperty B}
  {L : Type*} {D : L → Type*} [∀ l, Category* (D l)] [∀ l, Preadditive (D l)]
  [∀ l, HasZeroObject (D l)] [∀ l, HasShift (D l) ℤ] [∀ l (n : ℤ), (shiftFunctor (D l) n).Additive]
  [∀ l, Pretriangulated (D l)] (j : ∀ l, C ⥤ D l) [∀ l, (j l).CommShift ℤ]
  [∀ l, (j l).IsTriangulated]

include G hG hdetect adj in
/-- **Coherent objects are values of compact objects.** -/
theorem exists_retract_of_hasApproximations (hres : HasResolutions t V R) (hV : V ≤ t.le 0)
    (hVe : ∀ P, V P → factorsFiniteSums.{w} C (e.obj P)) {b : ℤ}
    (he : ∀ M, t.le 0 M → s.le b (e.obj M))
    (hc : ∀ K, factorsFiniteSums.{w} C K → ∃ n, t.ge n (c.obj K))
    (hj : ∀ E, factorsFiniteSums.{w} C E → ∃ l, ∀ (Z : C) (f : E ⟶ Z), (j l).map f = 0 → f = 0)
    {N : C} (hN : R ((c.obj N)⟦(-1 : ℤ)⟧)) {n₁ n₂ : ℤ} (h₁ : t.le n₁ (c.obj N))
    (h₂ : t.ge n₂ (c.obj N))
    (happ : HasApproximations.{w} j s (fun E => ∃ P, V P ∧ Nonempty (e.obj P ≅ E)) N) :
    ∃ K, factorsFiniteSums.{w} C K ∧ Nonempty (Retract (c.obj N) (c.obj K)) := by
  obtain ⟨i₀, happ⟩ := happ
  let M := (c.obj N)⟦(-1 : ℤ)⟧
  let i : M⟦(1 : ℤ)⟧ ≅ c.obj N := shiftNegShift (c.obj N) (1 : ℤ)
  have hM : t.le (n₁ + 1) M := t.le_shift n₁ (-1) (n₁ + 1) (by ring) _ h₁
  -- the first piece of the resolution
  let F := (factorsFiniteSums.{w} C).inverseImage e
  let Φ₀ : ObjectProperty B := F ⊓ t.le (n₁ + 1)
  have : Φ₀.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    ⟨F.ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1, (t.isLE₂ T hT _ ⟨h₁.2⟩ ⟨h₃.2⟩).le⟩
  have : Φ₀.ContainsZero := ⟨0, isZero_zero B, F.prop_zero, t.le_of_isLE _ _⟩
  have hshift {P : B} (hP : V P) (i : ℤ) : factorsFiniteSums.{w} C (e.obj (P⟦i⟧)) :=
    (factorsFiniteSums.{w} C).prop_of_iso ((e.commShiftIso i).symm.app P)
      ((factorsFiniteSums.{w} C).le_shift i _ (hVe P hP))
  have hle {P : B} (hP : V P) {i n : ℤ} (h : -i ≤ n) : t.le n (P⟦i⟧) :=
    t.le_monotone h _ (t.le_shift 0 i (-i) (by ring) _ (hV P hP))
  obtain ⟨m₀, r₀, hm₀, hm₁, hm₂⟩ : ∃ (m₀ : ℤ) (r₀ : ℕ), n₁ + 1 - r₀ = m₀ ∧ m₀ ≤ n₂ ∧ m₀ ≤ -i₀ :=
    ⟨_, (n₁ + 1 - min n₂ (-i₀)).toNat, rfl, by lia, by lia⟩
  obtain ⟨C₀, Q₀, g₀, q₀, w₀, hC₀, hC₀', hQ₀, hT₀⟩ := hres.exists_cone Φ₀ (n := n₁ + 1)
    (fun P hP i hi => ⟨hshift hP i, hle hP (by lia)⟩) hN hM r₀
  rw [hm₀] at hC₀'
  -- an approximation on a part where it is supported
  obtain ⟨l, hl⟩ := hj _ hQ₀.1
  obtain ⟨X, K, Z, ξ, p', q', κ, σ, hZ, hξ, hK, hσ, hX⟩ := happ l (n₁ + 1 + b + 1)
  obtain ⟨Y, p, q, hY⟩ := distinguished_cocone_triangle (κ ≫ ξ)
  obtain ⟨n₃, hn₃⟩ : ∃ n, t.ge n (c.obj Y) := by
    obtain ⟨n, hn⟩ := hc K hK
    exact ⟨min n₂ (n - 1), (t.isGE₂ _ (rot_of_distTriang _ (c.map_distinguished _ hY)) _
      ⟨t.ge_antitone (min_le_left _ _) _ h₂⟩
      ⟨t.ge_antitone (min_le_right _ _) _ (t.ge_shift n 1 (n - 1) (by ring) _ hn)⟩).ge⟩
  -- the second piece
  let Φ : ObjectProperty B := fun W => factorsFiniteSums.{w} C (e.obj W) ∧
    (∀ f : W ⟶ c.obj N, f = 0) ∧ ∀ (T : C) (ε : (e.obj W ⟶ T) →+ AddCircle (1 : ℚ)),
      IsCharacterDual ε → ∀ u : (j l).obj X ⟶ (j l).obj (T⟦(-1 : ℤ)⟧), u = 0
  have : Φ.IsClosedUnderIsomorphisms := ⟨fun {W W'} a ⟨h₁, h₂, h₃⟩ =>
    ⟨F.prop_of_iso a h₁, fun f => by rw [← cancel_epi a.hom, h₂ (a.hom ≫ f), comp_zero],
      fun T ε hT => h₃ T _ (hT.of_iso (e.mapIso a.symm))⟩⟩
  have : Φ.IsTriangulatedClosed₂ := .mk' fun T hT ⟨h₁, h₁', h₁''⟩ ⟨h₃, h₃', h₃''⟩ => by
    refine ⟨F.ext_of_isTriangulatedClosed₂ T hT h₁ h₃, fun f => ?_, fun D₂ ε₂ hD₂ u => ?_⟩
    · obtain ⟨f, rfl⟩ := Triangle.yoneda_exact₂ _ hT f (h₁' _)
      rw [h₃' f, comp_zero]
    · obtain ⟨D₁, ε₁, hD₁⟩ := exists_isCharacterDual G hG hdetect h₁
      obtain ⟨α, hα⟩ := hD₂.exists_map ε₁ (e.map T.mor₁)
      obtain ⟨D₃, β, γ, hD⟩ := distinguished_cocone_triangle α
      obtain ⟨ε₃, hD₃⟩ := hD₁.exists_cone hD₂ hα (e.map_distinguished _ hT) hD
      obtain ⟨v, rfl⟩ := Triangle.coyoneda_exact₂ _
        ((j l).map_distinguished _ (Triangle.shift_distinguished _ hD (-1))) u (h₃'' _ _ hD₃ _)
      exact (congrArg (· ≫ _) (h₁'' _ _ hD₁ v)).trans zero_comp
  have : Φ.ContainsZero := ⟨0, isZero_zero B, F.prop_zero, fun f => (isZero_zero B).eq_of_src _ _,
    fun T ε hT u => by
      have h1 : IsZero T := (IsZero.iff_id_eq_zero _).2 (hT.eq_zero _ fun f => by
        rw [(e.map_isZero (isZero_zero B)).eq_of_src (f ≫ 𝟙 T) 0, map_zero])
      exact ((j l).map_isZero ((shiftFunctor C (-1 : ℤ)).map_isZero h1)).eq_of_tgt _ _⟩
  obtain ⟨C₁, W, g₁, q₁, w₁, -, hC₁, hW, hT₁⟩ := hres.exists_cone Φ (n := m₀)
    (fun P hP i hi => ⟨hshift hP i, fun f => t.zero_of_isLE_of_isGE f (-i) n₂ (by lia)
      ⟨hle hP le_rfl⟩ ⟨h₂⟩, fun T ε hT u => by
        obtain ⟨ε', hT', -⟩ := hT.exists_shift (-i)
        let a := (shiftFunctorAdd' C (-i) (i - 1) (-1) (by ring)).app T
        rw [← cancel_mono ((j l).map a.hom), zero_comp]
        exact hX _ ⟨P, hP, ⟨(e.mapIso (shiftShiftNeg P i)).symm ≪≫ (e.commShiftIso (-i)).app _⟩⟩ _
          ε' hT' _ (by lia) _⟩) hC₀ hC₀' (m₀ - n₃).toNat
  obtain ⟨Q, v, w, hT⟩ := distinguished_cocone_triangle (g₀ ≫ g₁)
  let O := someOctahedron rfl hT₀ hT₁ hT
  -- the map to `N` vanishes modulo `K`
  let f : e.obj Q ⟶ N := (adj.homEquiv _ _).symm (w ≫ i.hom)
  have hf : f ≫ p = 0 := by
    obtain ⟨T₀, ε₀, hT₀'⟩ := exists_isCharacterDual G hG hdetect hQ₀.1
    obtain ⟨T, ε, hT'⟩ := exists_isCharacterDual G hG hdetect
      (F.ext_of_isTriangulatedClosed₂ _ O.mem hQ₀.1 hW.1)
    obtain ⟨α, hα⟩ := hT'.exists_map ε₀ (e.map O.m₁)
    have : s.IsLE ((e.obj Q₀)⟦n₁ + 1⟧) b := ⟨(s.le b).prop_of_iso ((e.commShiftIso _).app Q₀)
      (he _ (t.le_shift _ _ 0 (add_zero _) _ hQ₀.2))⟩
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : e.obj Q₀ ⟶ X, e.map O.m₁ ≫ f = f₀ ≫ ξ :=
      Triangle.coyoneda_exact₂ _ hξ _ (s.zero_of_isLE_of_isGE _ (n₁ + 1 + b) _ (by lia)
        (s.isLE_of_shift _ _ (n₁ + 1) b) ⟨hZ⟩)
    refine hT₀'.comp_eq_zero (j l) hT' hα (fun {Z} => hl Z) ?_ (fun g hg => ?_) (fun u hu => ?_)
      hσ hf₀
    · exact (assoc _ _ _).symm.trans (comp_distTriang_mor_zero₁₂ _ hY)
    · obtain ⟨g', rfl⟩ : ∃ g' : e.obj W ⟶ N, g = e.map O.m₃ ≫ g' :=
        Triangle.yoneda_exact₂ _ (e.map_distinguished _ O.mem) g hg
      have h1 : g' = 0 := (adj.homEquiv W N).injective (by
        rw [hW.2.1 (adj.homEquiv W N g'), hW.2.1 (adj.homEquiv W N 0)])
      exact (congrArg (e.map O.m₃ ≫ ·) h1).trans comp_zero
    · obtain ⟨T₁, β, γ, hD⟩ := distinguished_cocone_triangle α
      obtain ⟨ε₁, hT₁'⟩ := hT₀'.exists_cone hT' hα (e.map_distinguished _ O.mem) hD
      obtain ⟨v, rfl⟩ := Triangle.coyoneda_exact₂ _
        ((j l).map_distinguished _ (inv_rot_of_distTriang _ hD)) u hu
      exact (congrArg (· ≫ _) (hW.2.2 _ _ hT₁' v)).trans zero_comp
  have hp : c.map p = 0 := by
    have h1 : w ≫ i.hom ≫ c.map p = 0 := by
      have h2 := adj.homEquiv_naturality_right f p
      have h3 : adj.homEquiv Q N f = w ≫ i.hom := Equiv.apply_symm_apply _ _
      rw [hf, h3, assoc] at h2
      rw [← h2, adj.homEquiv_unit, Functor.map_zero, comp_zero]
    obtain ⟨x, hx⟩ : ∃ x : C₁⟦(1 : ℤ)⟧ ⟶ c.obj Y, i.hom ≫ c.map p = (-(g₀ ≫ g₁)⟦1⟧' ) ≫ x :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ h1
    have h2 : x = 0 := t.zero_of_isLE_of_isGE x (n₃ - 1) n₃ (by lia)
      ⟨t.le_monotone (by lia) _ (t.le_shift _ 1 (m₀ - (m₀ - n₃).toNat - 1) (by ring) _ hC₁)⟩ ⟨hn₃⟩
    rw [← cancel_epi i.hom, hx, h2, comp_zero, comp_zero]
  obtain ⟨τ, hτ⟩ := Triangle.coyoneda_exact₂ _ (c.map_distinguished _ hY) (𝟙 (c.obj N)) (by
    show 𝟙 _ ≫ c.map p = 0
    rw [hp, comp_zero])
  exact ⟨K, hK, ⟨⟨τ, c.map (κ ≫ ξ), hτ.symm⟩⟩⟩

end Engine

section Cells

variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- The objects built by extensions from the shifts by at most `m` of the objects of `V`. -/
def cells (V : ObjectProperty B) (m : ℤ) : ObjectProperty B := fun X =>
  ∀ (Φ : ObjectProperty B) [Φ.IsClosedUnderIsomorphisms] [Φ.IsTriangulatedClosed₂] [Φ.ContainsZero],
    (∀ P, V P → ∀ i ≤ m, Φ (P⟦i⟧)) → Φ X

/-- The object `M` maps to objects built from the shifts by at most `b` of the objects of `V`, with
fibres in arbitrarily high degrees. -/
def HasCoresolutions (t : TStructure B) (V : ObjectProperty B) (b : ℤ) (M : B) : Prop :=
  ∀ m : ℤ, ∃ (F Q : B) (f : F ⟶ M) (g : M ⟶ Q) (h : Q ⟶ F⟦(1 : ℤ)⟧), t.ge m F ∧ cells V b Q ∧
    Triangle.mk f g h ∈ distTriang B

end Cells

/-- All maps between the shifts of the values of two functors vanish if they do after a shift. -/
theorem eq_zero_of_map_shift {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [Preadditive D] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] (G : C₁ ⥤ D) [G.CommShift ℤ] (G' : C₂ ⥤ D)
    [G'.CommShift ℤ] {X : C₁} {T : C₂} {a b a' b' : ℤ} (h : b - a = b' - a')
    (H : ∀ u : G.obj (X⟦a⟧) ⟶ G'.obj (T⟦b⟧), u = 0) (u : G.obj (X⟦a'⟧) ⟶ G'.obj (T⟦b'⟧)) :
    u = 0 := by
  let i := G.mapIso ((shiftFunctorAdd' C₁ a' (a - a') a (by ring)).app X) ≪≫
    (G.commShiftIso (a - a')).app (X⟦a'⟧)
  let i' := G'.mapIso ((shiftFunctorAdd' C₂ b' (a - a') b (by lia)).app T) ≪≫
    (G'.commShiftIso (a - a')).app (T⟦b'⟧)
  refine (shiftFunctor D (a - a')).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi i.hom, ← cancel_mono i'.inv, comp_zero, zero_comp]
  exact H _

section Approximation

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {c : C ⥤ B} [c.CommShift ℤ] {d : B ⥤ C} [d.CommShift ℤ] [d.IsTriangulated]
  (adj : c ⊣ d) {s : TStructure C} {t : TStructure B} {V : ObjectProperty B}
  {L : Type*} {D : L → Type*} [∀ l, Category* (D l)] [∀ l, Preadditive (D l)]
  [∀ l, HasZeroObject (D l)] [∀ l, HasShift (D l) ℤ] [∀ l (n : ℤ), (shiftFunctor (D l) n).Additive]
  [∀ l, Pretriangulated (D l)] (j : ∀ l, C ⥤ D l) [∀ l, (j l).CommShift ℤ]
  [∀ l, (j l).IsTriangulated] (Q : C ⥤ C) [Q.CommShift ℤ] [Q.IsTriangulated]

include adj in
/-- **Approximations of the values of the right adjoint.** -/
theorem hasApproximations_of_hasCoresolutions {b₀ b₁ b₂ : ℤ} {M : B}
    (hM : HasCoresolutions t V b₀ M) (hd : ∀ P, V P → factorsFiniteSums.{w} C (d.obj P))
    (hc : ∀ F, s.le 0 F → t.le b₁ (c.obj F)) (hQ : ∀ F, s.ge 0 F → s.ge (-b₂) (Q.obj F))
    {A : ObjectProperty C}
    -- truncations of compact objects are summands of compact objects
    (hcap : ∀ l F, factorsFiniteSums.{w} C F → ∀ (n : ℤ) (X Z : C) (f : X ⟶ F) (g : F ⟶ Z)
      (h : Z ⟶ X⟦(1 : ℤ)⟧), s.le n X → s.ge (n + 1) Z → Triangle.mk f g h ∈ distTriang C →
        ∃ (K : C) (κ : K ⟶ Q.obj X) (σ : (j l).obj (Q.obj X) ⟶ (j l).obj K),
          factorsFiniteSums.{w} C K ∧ σ ≫ (j l).map κ = 𝟙 _)
    -- duals have finite injective dimension on each part
    (hinj : ∀ l, ∃ b : ℤ, ∀ E, A E → ∀ (T : C) (ε : (E ⟶ T) →+ AddCircle (1 : ℚ)),
      IsCharacterDual ε → ∀ Z, s.ge 0 Z → ∀ i ≥ b, ∀ u : (j l).obj (Q.obj Z) ⟶ (j l).obj (T⟦i⟧),
        u = 0)
    -- the lower bound
    {b₃ : ℤ} (hlow : ∀ l E, A E → ∀ (T : C) (ε : (E ⟶ T) →+ AddCircle (1 : ℚ)), IsCharacterDual ε →
      ∀ P, V P → ∀ i ≥ b₃, ∀ u : (j l).obj (Q.obj (d.obj P)) ⟶ (j l).obj (T⟦i⟧), u = 0) :
    HasApproximations.{w} j s A (Q.obj (d.obj M)) := by
  refine ⟨b₃ + b₀, fun l b => ?_⟩
  obtain ⟨b₄, hinj⟩ := hinj l
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℤ, b + b₂ ≤ m + 1 ∧ b₄ ≤ b₃ + b₀ + (m + 2) :=
    ⟨max (b + b₂) (b₄ - (b₃ + b₀)), by lia, by lia⟩
  obtain ⟨X, Z, hX, hZ, f, g, h, hT⟩ := s.exists_triangle (d.obj M) m (m + 1) rfl
  obtain ⟨F, P, f', g', h', hF, hP, hT'⟩ := hM (m + 2 + b₁)
  -- the truncation of the approximation
  have hF' : s.ge (m + 2) (d.obj F) := by
    refine ((s.isGE_iff_orthogonal (m + 1) (m + 2) (by ring) _).2 fun Y u hY => ?_).ge
    have h1 : t.le (m + 1 + b₁) (c.obj Y) := by
      have h2 := hc _ (s.le_shift (m + 1) (m + 1) 0 (add_zero _) _ hY.le)
      have h3 := t.le_shift b₁ (-(m + 1)) (m + 1 + b₁) (by ring) _ h2
      exact (t.le _).prop_of_iso ((shiftFunctor B (-(m + 1))).mapIso
        ((c.commShiftIso (m + 1)).app Y) ≪≫ shiftShiftNeg (c.obj Y) (m + 1)) h3
    refine (adj.homEquiv Y F).symm.injective ?_
    exact (t.zero_of_isLE_of_isGE _ (m + 1 + b₁) (m + 2 + b₁) (by lia) ⟨h1⟩ ⟨hF⟩).trans
      (t.zero_of_isLE_of_isGE _ (m + 1 + b₁) (m + 2 + b₁) (by lia) ⟨h1⟩ ⟨hF⟩).symm
  obtain ⟨Z', g₁, h₁, hT₁⟩ := distinguished_cocone_triangle (f ≫ d.map g')
  have O := someOctahedron rfl hT (rot_of_distTriang _ (d.map_distinguished _ hT')) hT₁
  have hZ' : s.ge (m + 1) Z' := (s.isGE₂ _ O.mem _ ⟨hZ⟩
    ⟨s.ge_antitone (by lia) _ (s.ge_shift (m + 2) 1 (m + 1) (by ring) _ hF')⟩).ge
  -- it is the truncation of a compact object
  let Φ₀ := (factorsFiniteSums.{w} C).inverseImage d
  have hdP : factorsFiniteSums.{w} C (d.obj P) := hP Φ₀ fun P hP i _ =>
    (factorsFiniteSums.{w} C).prop_of_iso ((d.commShiftIso i).symm.app P)
      ((factorsFiniteSums.{w} C).le_shift i _ (hd P hP))
  obtain ⟨K, κ, σ, hK, hσ⟩ := hcap l _ hdP m X Z' _ g₁ h₁ hX hZ' hT₁
  refine ⟨Q.obj X, K, Q.obj Z, Q.map f, Q.map g, Q.map h ≫ (Q.commShiftIso (1 : ℤ)).hom.app X, κ, σ,
    ?_, Q.map_distinguished _ hT, hK, hσ, fun E hE T ε hε i hi u => ?_⟩
  · exact s.ge_antitone (by lia) _ ((s.ge _).prop_of_iso ((shiftFunctor C (-(m + 1))).mapIso
      ((Q.commShiftIso (m + 1)).app Z) ≪≫ shiftShiftNeg (Q.obj Z) (m + 1))
        (s.ge_shift (-b₂) (-(m + 1)) (m + 1 - b₂) (by ring) _
          (hQ _ (s.ge_shift (m + 1) (m + 1) 0 (add_zero _) _ hZ))))
  -- maps to duals extend to the compact object
  obtain ⟨v, rfl⟩ : ∃ v : (j l).obj (Q.obj (d.obj P)) ⟶ (j l).obj (T⟦i⟧),
      u = (j l).map (Q.map (f ≫ d.map g')) ≫ v :=
    Triangle.yoneda_exact₂ _ ((j l).map_distinguished _ (Q.map_distinguished _
      (inv_rot_of_distTriang _ hT₁))) u (eq_zero_of_map_shift (Q ⋙ j l) (j l) (a := m + 1)
        (b := i + (m + 2)) (by ring) (hinj E hE T ε hε _
          (s.ge_shift (m + 1) (m + 1) 0 (by ring) _ hZ') _ (by lia)) _)
  let Φ : ObjectProperty B := fun W => ∀ v : (j l).obj (Q.obj (d.obj W)) ⟶ (j l).obj (T⟦i⟧), v = 0
  have : Φ.IsClosedUnderIsomorphisms := ⟨fun {W W'} a h v => by
    rw [← cancel_epi ((j l).map (Q.map (d.map a.hom))), comp_zero]
    exact h _⟩
  have : Φ.IsTriangulatedClosed₂ := .mk' fun T' hT' h₁ h₃ v => by
    obtain ⟨v, rfl⟩ := Triangle.yoneda_exact₂ _ ((j l).map_distinguished _ (Q.map_distinguished _
      (d.map_distinguished _ hT'))) v (h₁ _)
    exact (congrArg (_ ≫ ·) (h₃ v)).trans comp_zero
  have : Φ.ContainsZero := ⟨0, isZero_zero B, fun v => ((j l).map_isZero (Q.map_isZero
    (d.map_isZero (isZero_zero B)))).eq_of_src _ _⟩
  have h1 : Φ P := hP Φ fun P hP i' hi' => eq_zero_of_map_shift (d ⋙ Q ⋙ j l) (j l) (a := 0)
    (b := i - i') (by ring) fun v => by
      rw [← cancel_epi ((d ⋙ Q ⋙ j l).map ((shiftFunctorZero B ℤ).app P).inv), comp_zero]
      exact hlow l E hE T ε hε P hP _ (by lia) _
  rw [h1 v, comp_zero]

end Approximation

end CategoryTheory.Triangulated
