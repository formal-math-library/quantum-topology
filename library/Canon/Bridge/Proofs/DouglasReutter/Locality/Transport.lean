/-
Labelled sums carried along bijections of the labels that fit.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Bases

/-!
# Transport of labelled sums

A label fits a simplex when it is one that the choice allows there.  A labelling with non-zero
weights fits everywhere, so the sum over a complex is carried to the renamed complex by maps
that are bijections on the labels that fit and keep every weight.  The weight of a 4-simplex
needs to be kept only where its tetrahedra carry states that agree with their triangles, and
the renamed complex may use any frames.

* `DouglasReutter.Locality.Fits`: fitting labels.
* `DouglasReutter.Locality.fits_of_weight_ne_zero`: labellings that count fit.
* `DouglasReutter.Locality.complexSum_eq_complexSum_of_transport`: the transport.
-/

open Canon.Pachner

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  {V : Type*} [LinearOrder V]

/-- The 1-morphism `f` fits the triangle `s`: its objects are allowed on the edges and it is
allowed on the triangle. -/
def FitsTri (R : Choice ω V) (s : Finset V) {A X Y : B} (f : M.tensorObj A X ⟶ Y) : Prop :=
  ∃ x y z, x < y ∧ y < z ∧ s = {x, y, z} ∧ A ∈ R.obj {x, y} ∧ X ∈ R.obj {y, z} ∧
    Y ∈ R.obj {x, z} ∧ f ∈ R.hom s A X Y

/-- The state `τ` fits the tetrahedron `s`: so do its four 1-morphisms. -/
def FitsTet (R : Choice ω V) (s : Finset V) (τ : TetLabel ω) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ s = {a, b, c, d} ∧ FitsTri R {b, c, d} τ.t₁₂₃.1 ∧
    FitsTri R {a, c, d} τ.t₀₂₃.1 ∧ FitsTri R {a, b, d} τ.t₀₁₃.1 ∧ FitsTri R {a, b, c} τ.t₀₁₂.1

/-- The label fits the simplex `s`. -/
def Fits (R : Choice ω V) (s : Finset V) : Label ω k → Prop
  | .inl a => s.card = 2 ∧ a.1 ∈ R.obj s
  | .inr (.inl ⟨_, _, _, f⟩) => FitsTri R s f.1
  | .inr (.inr ⟨τ, _⟩) => FitsTet R s τ

/-- The three vertices of a triangle in order. -/
theorem exists_lt_lt_eq {s : Finset V} (hs : s.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ s = {x, y, z} := by
  set v := s.orderEmbOfFin hs
  refine ⟨v 0, v 1, v 2, v.strictMono (by decide), v.strictMono (by decide), ?_⟩
  rw [← Finset.image_orderEmbOfFin_univ s hs,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from by decide]
  simp only [Finset.image_insert, Finset.image_singleton, v]

/-- The four vertices of a tetrahedron in order. -/
theorem exists_lt_lt_lt_eq {s : Finset V} (hs : s.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ s = {a, b, c, d} := by
  set v := s.orderEmbOfFin hs
  refine ⟨v 0, v 1, v 2, v 3, v.strictMono (by decide), v.strictMono (by decide),
    v.strictMono (by decide), ?_⟩
  rw [← Finset.image_orderEmbOfFin_univ s hs,
    show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp only [Finset.image_insert, Finset.image_singleton, v]

/-- The listing of three vertices in order. -/
theorem orderEmbOfFin_three {s : Finset V} {x y z : V} (hxy : x < y) (hyz : y < z)
    (hs : s = {x, y, z}) (h3 : s.card = 3) :
    s.orderEmbOfFin h3 0 = x ∧ s.orderEmbOfFin h3 1 = y ∧ s.orderEmbOfFin h3 2 = z := by
  subst hs
  have hm : StrictMono ![x, y, z] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [hxy, hyz]
  have := Finset.orderEmbOfFin_unique h3 (f := ![x, y, z]) (fun i => by fin_cases i <;> simp) hm
  refine ⟨?_, ?_, ?_⟩ <;> rw [← this] <;> rfl

/-- The listing of four vertices in order. -/
theorem orderEmbOfFin_four {s : Finset V} {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hs : s = {a, b, c, d}) (h4 : s.card = 4) :
    s.orderEmbOfFin h4 0 = a ∧ s.orderEmbOfFin h4 1 = b ∧ s.orderEmbOfFin h4 2 = c ∧
      s.orderEmbOfFin h4 3 = d := by
  subst hs
  have hm : StrictMono ![a, b, c, d] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [hab, hbc, hcd]
  have := Finset.orderEmbOfFin_unique h4 (f := ![a, b, c, d])
    (fun i => by fin_cases i <;> simp) hm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← this] <;> rfl

/-- The four faces of a tetrahedron. -/
theorem erase_four {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset V).erase a = {b, c, d} ∧
      ({a, b, c, d} : Finset V).erase b = {a, c, d} ∧
      ({a, b, c, d} : Finset V).erase c = {a, b, d} ∧
      ({a, b, c, d} : Finset V).erase d = {a, b, c} := by
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;>
    constructor <;> intro hx
  · tauto
  · rcases hx with rfl | rfl | rfl <;> simp [hab.ne', hac.ne', had.ne']
  · tauto
  · rcases hx with rfl | rfl | rfl <;> simp [hab.ne, hbc.ne', hbd.ne']
  · tauto
  · rcases hx with rfl | rfl | rfl <;> simp [hac.ne, hbc.ne, hcd.ne']
  · tauto
  · rcases hx with rfl | rfl | rfl <;> simp [had.ne, hbd.ne, hcd.ne]

variable [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S' : Pivotal P)
  (R : Choice ω V) {σ : Finset V → ℤˣ}

/-- **A labelling with non-zero weights fits.** -/
theorem fits_of_weight_ne_zero {D : Finset (Finset V)}
    (hD : ∀ s ∈ D, ∀ t ⊆ s, 2 ≤ t.card → t.card ≤ 4 → t ∈ D) {f : Finset V → Label ω k}
    (hf : ∀ s ∈ D, s.card ≤ 4 → weight h S' R σ f s ≠ 0) :
    ∀ s ∈ labelled D, Fits R s (f s) := by
  have edge : ∀ e ∈ D, e.card = 2 → ∀ A, IsObj (f e) A → A ∈ R.obj e := by
    intro e he h2 A hA
    have hw := hf e he (by omega)
    rw [weight, if_neg (by omega), if_pos h2] at hw
    obtain ⟨a, ha⟩ : ∃ a, f e = .inl a := by
      rcases hfe : f e with a | l
      · exact ⟨a, rfl⟩
      · rw [hfe] at hA
        exact hA.elim
    rw [ha] at hw hA
    have hA' : a.1 = A := hA
    simp only [edgeWeight, ne_eq, ite_eq_right_iff, not_forall] at hw
    exact hA' ▸ hw.1
  have tri : ∀ t ∈ D, t.card = 3 → ∃ (A X Y : B) (g : ω.hom A X Y),
      f t = .ofTri g ∧ FitsTri R t g.1 := by
    intro t ht h3
    obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_lt_lt_eq h3
    obtain ⟨e₀, e₁, e₂⟩ := orderEmbOfFin_three hxy hyz rfl h3
    have hw := hf _ ht (by omega)
    rw [weight, if_neg (by omega), if_neg (by omega), dif_pos h3] at hw
    simp only [e₀, e₁, e₂] at hw
    rcases hft : f {x, y, z} with a | ⟨A, X, Y, g⟩ | l
    · rw [hft] at hw
      exact absurd rfl hw
    · rw [hft] at hw
      simp only [triWeight, ne_eq, ite_eq_right_iff, not_forall] at hw
      obtain ⟨⟨hA, hX, hY, hg⟩, -⟩ := hw
      have sub : ∀ p q, p ∈ ({x, y, z} : Finset V) → q ∈ ({x, y, z} : Finset V) → p ≠ q →
          ({p, q} : Finset V) ∈ D := fun p q hp hq hpq =>
        hD _ ht _ (Finset.insert_subset_iff.2 ⟨hp, Finset.singleton_subset_iff.2 hq⟩)
          (by rw [Finset.card_pair hpq]) (by rw [Finset.card_pair hpq]; norm_num)
      exact ⟨A, X, Y, g, rfl, x, y, z, hxy, hyz, rfl,
        edge _ (sub x y (by simp) (by simp) hxy.ne) (Finset.card_pair hxy.ne) A hA,
        edge _ (sub y z (by simp) (by simp) hyz.ne) (Finset.card_pair hyz.ne) X hX,
        edge _ (sub x z (by simp) (by simp) (hxy.trans hyz).ne)
          (Finset.card_pair (hxy.trans hyz).ne) Y hY, hg⟩
    · rw [hft] at hw
      exact absurd rfl hw
  intro s hs
  obtain ⟨hs, h2, h4⟩ := Finset.mem_filter.1 hs
  obtain hc | hc | hc : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  · have hw := hf s hs (by omega)
    rw [weight, if_neg (by omega), if_pos hc] at hw
    rcases hfs : f s with a | l
    · rw [hfs] at hw
      simp only [edgeWeight, ne_eq, ite_eq_right_iff, not_forall] at hw
      exact ⟨hc, hw.1⟩
    · rw [hfs] at hw
      exact absurd rfl hw
  · obtain ⟨A, X, Y, g, hg, hfit⟩ := tri s hs hc
    rw [hg]
    exact hfit
  · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_lt_lt_lt_eq hc
    obtain ⟨e₀, e₁, e₂, e₃⟩ := orderEmbOfFin_four hab hbc hcd rfl hc
    obtain ⟨r₀, r₁, r₂, r₃⟩ := erase_four hab hbc hcd
    have hw := hf _ hs (by omega)
    rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hc] at hw
    simp only [e₀, e₁, e₂, e₃, r₀, r₁, r₂, r₃] at hw
    rcases hfs : f {a, b, c, d} with l | l | ⟨τ, i⟩
    · rw [hfs] at hw
      exact absurd rfl hw
    · rw [hfs] at hw
      exact absurd rfl hw
    rw [hfs] at hw
    simp only [tetWeight, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨k₀, k₁, k₂, k₃⟩, -⟩ := hw
    have face : ∀ (x : V) {A X Y : B} (g : ω.hom A X Y), x ∈ ({a, b, c, d} : Finset V) →
        f (({a, b, c, d} : Finset V).erase x) = .ofTri g →
          FitsTri R (({a, b, c, d} : Finset V).erase x) g.1 := by
      intro x A X Y g hx hg
      have h3 : (({a, b, c, d} : Finset V).erase x).card = 3 := by
        rw [Finset.card_erase_of_mem hx, hc]
      obtain ⟨A', X', Y', g', hg', hfit⟩ :=
        tri _ (hD _ hs _ (Finset.erase_subset x _) (by omega) (by omega)) h3
      rw [hg] at hg'
      cases hg'
      exact hfit
    exact ⟨a, b, c, d, hab, hbc, hcd, rfl, r₀ ▸ face a _ (by simp) (r₀.symm ▸ k₀),
      r₁ ▸ face b _ (by simp) (r₁.symm ▸ k₁), r₂ ▸ face c _ (by simp) (r₂.symm ▸ k₂),
      r₃ ▸ face d _ (by simp) (r₃.symm ▸ k₃)⟩

variable {ρ : Palette M} {W : Type*} [LinearOrder W] (R' : Choice ρ W) {τ : Finset W → ℤˣ}
  (Φ : Finset W → Frame h S' ρ) {F : Finset (Finset V)} {S : Finset V}

/-- **Transport of the sum** along maps that are bijections on the labels that fit and keep the
weights. -/
theorem complexSum_eq_complexSum_of_transport (π : V ≃ W) (hF : ∀ f ∈ F, f.card = 5)
    (hτ : IsClosedSigned (F.image (Finset.image π)) τ)
    (e : Finset V → Label ω k → Label ρ k)
    (hinj : ∀ s ∈ labelled (facesOf F S), Set.InjOn (e s) {l | Fits R s l})
    (hsurj : ∀ s ∈ labelled (facesOf F S), ∀ l', Fits R' (s.image π) l' →
      ∃ l, Fits R s l ∧ e s l = l')
    (hlow : ∀ f : Finset V → Label ω k, (∀ s ∈ labelled (facesOf F S), Fits R s (f s)) →
      ∀ s ∈ facesOf F S, s.card ≤ 4 →
        weight h S' R' τ (fun t => e (t.image π.symm) (f (t.image π.symm))) (s.image π) =
          weight h S' R σ f s)
    (hpent : ∀ f : Finset V → Label ω k, (∀ s ∈ labelled (facesOf F S), Fits R s (f s)) →
      ∀ s ∈ F, (∀ a ∈ s, weight h S' R σ f (s.erase a) ≠ 0) →
        weightWith h S' R' Φ τ (fun t => e (t.image π.symm) (f (t.image π.symm))) (s.image π) =
          weight h S' R σ f s)
    (f₀ : Finset V → Label ω k) (f₁ : Finset W → Label ρ k) :
    complexSum h S' R σ (facesOf F S) f₀ =
      complexSum h S' R' τ (facesOf (F.image (Finset.image π)) (S.image π)) f₁ := by
  classical
  have hi : Function.Injective (Finset.image π) := Finset.image_injective π.injective
  have hback : ∀ s : Finset V, (s.image π).image π.symm = s := fun s => by
    rw [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]
  have hforth : ∀ t : Finset W, (t.image π.symm).image π = t := fun t => by
    rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  rw [← complexSumWith_eq (R := R') hτ Φ f₁, facesOf_image]
  set D := facesOf F S
  have hD : ∀ s ∈ D, ∀ t ⊆ s, 2 ≤ t.card → t ∈ D := fun s hs t hts h2 => mem_facesOf.2 <| by
    rcases mem_facesOf.1 hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, -, rfl⟩
    · rw [Finset.subset_empty.1 hts] at h2
      simp at h2
    · exact Or.inl (Or.inr ⟨f, hf, hts.trans hsf⟩)
    · have := Finset.card_le_card hts
      simp at this
      omega
  have hle : ∀ s ∈ D, s.card ≤ 5 := fun s hs => by
    rcases mem_facesOf.1 hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, -, rfl⟩
    · simp
    · exact (Finset.card_le_card hsf).trans (hF f hf).le
    · simp
  have hl : labelled (D.image (Finset.image π)) = (labelled D).image (Finset.image π) := by
    rw [labelled, labelled, Finset.filter_image]
    simp only [Finset.card_image_of_injective _ π.injective]
  have hpre : ∀ t ∈ labelled (D.image (Finset.image π)), t.image π.symm ∈ labelled D :=
    fun t ht => by
      rw [hl] at ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      rwa [hback]
  have hpush : ∀ s ∈ labelled D, s.image π ∈ labelled (D.image (Finset.image π)) :=
    fun s hs => hl ▸ Finset.mem_image_of_mem _ hs
  have := finite_label (ω := ω) (k := k)
  have := finite_label (ω := ρ) (k := k)
  have := Fintype.ofFinite (Label ω k)
  have := Fintype.ofFinite (Label ρ k)
  rw [complexSum, complexSumWith, sumOver, sumOver, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  let ext : (labelled D → Label ω k) → Finset V → Label ω k := fun g a =>
    if ha : a ∈ labelled D then g ⟨a, ha⟩ else f₀ a
  let ext' : (labelled (D.image (Finset.image π)) → Label ρ k) → Finset W → Label ρ k := fun g a =>
    if ha : a ∈ labelled (D.image (Finset.image π)) then g ⟨a, ha⟩ else f₁ a
  let G : (labelled D → Label ω k) → labelled (D.image (Finset.image π)) → Label ρ k := fun g t =>
    e (t.1.image π.symm) (g ⟨_, hpre t.1 t.2⟩)
  -- the weights of a fitting labelling
  have key : ∀ g, (∀ s ∈ labelled D, Fits R s (ext g s)) →
      ∏ s ∈ D.image (Finset.image π), weightWith h S' R' Φ τ (ext' (G g)) s =
        ∏ s ∈ D, weight h S' R σ (ext g) s := by
    intro g hg
    rw [Finset.prod_image hi.injOn]
    have hagree : ∀ s ∈ D, ∀ t ⊆ s.image π, 2 ≤ t.card → t.card ≤ 4 →
        ext' (G g) t = e (t.image π.symm) (ext g (t.image π.symm)) := by
      intro s hs t ht h2 h4
      have hts : t.image π.symm ⊆ s := hback s ▸ Finset.image_subset_image ht
      have hc : (t.image π.symm).card = t.card := Finset.card_image_of_injective _ π.symm.injective
      have hm : t.image π.symm ∈ labelled D :=
        Finset.mem_filter.2 ⟨hD s hs _ hts (hc ▸ h2), hc ▸ h2, hc ▸ h4⟩
      simp only [ext', dif_pos (hforth t ▸ hpush _ hm), G, ext, dif_pos hm]
    -- below dimension four the weights agree
    have low : ∀ s ∈ D, s.card ≤ 4 →
        weightWith h S' R' Φ τ (ext' (G g)) (s.image π) = weight h S' R σ (ext g) s := by
      intro s hs h4
      have hc : (s.image π).card = s.card := Finset.card_image_of_injective _ π.injective
      rw [weightWith, dif_neg (by omega), ← hlow (ext g) hg s hs h4]
      exact weight_congr h S' R' (hagree s hs) fun _ => rfl
    by_cases hz : ∀ s ∈ D, s.card = 4 → weight h S' R σ (ext g) s ≠ 0
    · refine Finset.prod_congr rfl fun s hs => ?_
      by_cases h5 : s.card = 5
      swap
      · exact low s hs (by have := hle s hs; omega)
      have hsF := mem_of_mem_facesOf_of_card hF hs h5
      have hc : (s.image π).card = 5 := by rw [Finset.card_image_of_injective _ π.injective, h5]
      rw [← hpent (ext g) hg s hsF fun a ha => hz _
        (hD s hs _ (Finset.erase_subset a s) (by rw [Finset.card_erase_of_mem ha, h5]; norm_num))
        (by rw [Finset.card_erase_of_mem ha, h5]), weightWith, weightWith, dif_pos hc, dif_pos hc]
      congr 1
      funext i
      have h4 : ((s.image π).erase ((s.image π).orderEmbOfFin hc i)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ hc i), hc]
      exact hagree s hs _ (Finset.erase_subset _ _) (by omega) (by omega)
    · push Not at hz
      obtain ⟨s, hs, h4, hw⟩ := hz
      rw [Finset.prod_eq_zero hs hw, Finset.prod_eq_zero hs ((low s hs h4.le).trans hw)]
  have fits_of_ne : ∀ g, ∏ s ∈ D, weight h S' R σ (ext g) s ≠ 0 →
      ∀ s ∈ labelled D, Fits R s (ext g s) := fun g hne =>
    fits_of_weight_ne_zero h S' R (fun s hs t ht h2 _ => hD s hs t ht h2)
      fun s hs _ => Finset.prod_ne_zero_iff.1 hne s hs
  refine Finset.sum_bij_ne_zero (fun g _ _ => G g) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro g₁ _ h₁ g₂ _ h₂ hG
    funext ⟨s, hs⟩
    have hG' := congrFun hG ⟨_, hpush s hs⟩
    simp only [G, hback] at hG'
    have f₁' := fits_of_ne g₁ h₁ s hs
    have f₂' := fits_of_ne g₂ h₂ s hs
    simp only [ext, dif_pos hs] at f₁' f₂'
    exact hinj s hs f₁' f₂' hG'
  · intro g' _ hne
    have hfit' : ∀ s ∈ labelled (D.image (Finset.image π)), Fits R' s (ext' g' s) := by
      refine fits_of_weight_ne_zero h S' R' (σ := τ) (fun s hs t ht h2 _ => ?_) fun s hs h4 => ?_
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
        have hts : t.image π.symm ⊆ r := hback r ▸ Finset.image_subset_image ht
        refine Finset.mem_image.2 ⟨_, hD r hr _ hts ?_, hforth t⟩
        rwa [Finset.card_image_of_injective _ π.symm.injective]
      · have hw := Finset.prod_ne_zero_iff.1 hne s hs
        rwa [weightWith, dif_neg (by omega)] at hw
    have hchoose : ∀ s : labelled D, ∃ l, Fits R s.1 l ∧ e s.1 l = g' ⟨_, hpush s.1 s.2⟩ :=
      fun s => hsurj s.1 s.2 _ (by
        have := hfit' _ (hpush s.1 s.2)
        rwa [show ext' g' (s.1.image π) = g' ⟨_, hpush s.1 s.2⟩ from dif_pos _] at this)
    choose g hgfit hge using hchoose
    have hG : G g = g' := funext fun ⟨t, ht⟩ =>
      (hge ⟨_, hpre t ht⟩).trans (congrArg g' (Subtype.ext (hforth t)))
    refine ⟨g, Finset.mem_univ _, ?_, hG⟩
    rw [← key g fun s hs => by simpa only [ext, dif_pos hs] using hgfit ⟨s, hs⟩, hG]
    exact hne
  · intro g _ hne
    exact (key g (fits_of_ne g hne)).symm

end DouglasReutter.Locality
