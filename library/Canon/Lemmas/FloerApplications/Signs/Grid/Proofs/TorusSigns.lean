/-
The signs of the rigid discs of the torus diagram of a grid are signs of its empty rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.RectangleOrbit
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.Grid.ConnectedSum.SquareRelation
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Signs of empty rectangles from coherent orientations

Let every class with the chain of an empty rectangle have one orbit of discs, let every disc of
index one have a sign and let the signed broken pairs of each class of index two between different
generators cancel.  Then the coherent orientation gives every empty rectangle a sign, every square
anticommutes, and the signed count of the classes that avoid a set of squares is the signed count
of the rectangles avoiding it (Manolescu, Ozsváth and Sarkar, proof of Theorem 1.1, with signs).

## Main results

* `FarFloer.Signs.sum_classCount`: the classes with discs are rectangles.
* `FarFloer.Signs.exists_rectangleSigns`: the signs.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Grid
open Grid (EmptyRectB State juxt)
open scoped Manifold ContDiff

namespace FarFloer.Signs

variable {n : ℕ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace AngleTorus n))}

/-- The signed number of orbits of one class. -/
def classCount (o : CoherentOrientation 𝒥 (torus (range ∘ horizontal n))
      (torus (range ∘ vertical n)))
    (J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace AngleTorus n)) {x y : State n}
    (φ : GridClass n x y) : ℤ :=
  ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
    (torus (range ∘ vertical n)) (gridGenerators n x : SymmetricProductSpace AngleTorus n)
    (gridGenerators n y) φ, o.diskSign (x := gridGenerators n x) (y := gridGenerators n y) J φ O

/-- Some class between the ends of an empty rectangle has its chain. -/
theorem exists_class_chain (r : EmptyRectB n) {x y : State n} (hs : r.src = x) (ht : r.tgt = y) :
    ∃ φ : GridClass n x y, ∀ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
      cellValue n f = r.rect.chain := by
  subst hs ht
  exact exists_class_cellValue_eq_chain r

variable (G : _root_.Grid.Diagram n) (hn : n ≠ 0) {A : AnalyticData (torusDiagram G hn)}
  {o : CoherentOrientation 𝒥 (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))}
  {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace AngleTorus n)}

/-- A class of index one with a non-zero count has the chain of an empty rectangle. -/
theorem exists_rect_of_classCount_ne_zero (hJ : A.IsPath J) {x y : State n}
    {φ : GridClass n x y}
    (hμ : IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1)
    (h : classCount o J φ ≠ 0) {f : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f) :
    ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect.chain = cellValue n f := by
  obtain ⟨O, hO, -⟩ : ∃ O ∈ unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
      (torus (range ∘ vertical n)) (gridGenerators n x : SymmetricProductSpace AngleTorus n)
      (gridGenerators n y) φ,
      o.diskSign (x := gridGenerators n x) (y := gridGenerators n y) J φ O ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h (finsum_mem_eq_zero_of_forall_eq_zero hno)
  obtain ⟨u, hu, rfl⟩ := hO
  have hpos : ∀ p, 0 ≤ cellValue n f p := fun p => by
    have hoff : squareCentre n p.1 p.2 ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) :=
      squareCentre_notMem p.1 p.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hoff ((hf _ hoff _).2 rfl)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X 0 (Subsingleton.elim _ _)
  have h4 := index_eq_pointSum hn2 (fun x y φ μ f hμ hf =>
    (torusDiagram G hn).maslovIndex_eq_measures (gridGenerators n x) (gridGenerators n y) hμ hf)
    hμ hf
  exact (existsUnique_emptyRectB_chain_eq (cornerDiff_cellValue_eq hf) hpos (by omega)).exists

variable {σ : EmptyRectB n → ℤˣ}

/-- The counts of the classes with a property of their chains are those of the rectangles with
it. -/
theorem sum_classCount (hJ : A.IsPath J)
    (hσ : ∀ r x y, r.src = x → r.tgt = y → ∀ (φ : GridClass n x y) f,
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → cellValue n f = r.rect.chain →
        classCount o J φ = σ r)
    {x y : State n} (C : (Fin n × Fin n → ℤ) → Prop) [DecidablePred C]
    (P : GridClass n x y → Prop) [DecidablePred P]
    (hP : ∀ φ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
      (P φ ↔ IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 ∧ C (cellValue n f))) :
    ∑ᶠ φ, (if P φ then classCount o J φ else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ C r.rect.chain),
        (σ r : ℤ) := by
  classical
  set R := Finset.univ.filter fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ C r.rect.chain
  choose cls hcls using fun r : R =>
    exists_class_chain r.1 (Finset.mem_filter.1 r.2).2.1 (Finset.mem_filter.1 r.2).2.2.1
  choose dom hdom using fun r : R => exists_isDomain (cls r)
  have hinj : Function.Injective cls := fun r r' e => by
    refine Subtype.ext (eq_of_src_eq_of_chain_eq
      ((Finset.mem_filter.1 r.2).2.1.trans (Finset.mem_filter.1 r'.2).2.1.symm) ?_)
    rw [← hcls r _ (hdom r), hcls r' _ (e ▸ hdom r)]
  rw [finsum_eq_sum_of_support_subset _ (s := R.attach.image cls) fun φ hφ => ?_,
    Finset.sum_image hinj.injOn, ← Finset.sum_attach R fun r => (σ r : ℤ)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨hs, ht, hC⟩ := (Finset.mem_filter.1 r.2).2
    have hμ : IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) (cls r) 1 := by
      have key : ∀ (r' : EmptyRectB n) (x' y' : State n), r'.src = x' → r'.tgt = y' →
          ∀ (φ : GridClass n x' y') f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
            cellValue n f = r'.rect.chain →
              IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 := by
        rintro r' _ _ rfl rfl φ f hf hval
        exact isMaslovIndex_one_of_chain G hn r' hf hval
      exact key r.1 x y hs ht _ _ (hdom r) (hcls r _ (hdom r))
    rw [if_pos ((hP _ _ (hdom r)).2 ⟨hμ, by rwa [hcls r _ (hdom r)]⟩)]
    exact hσ r.1 x y hs ht _ _ (hdom r) (hcls r _ (hdom r))
  · obtain ⟨hφP, hne⟩ := ite_ne_right_iff.1 hφ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨hμ, hC⟩ := (hP φ f hf).1 hφP
    obtain ⟨r, hs, ht, hD⟩ := exists_rect_of_classCount_ne_zero G hn hJ hμ hne hf
    have hr : r ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, ht, hD ▸ hC⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨r, hr⟩, Finset.mem_attach _ _, ?_⟩)
    exact eq_of_isDomain_torusDiagram G hn (hdom _) hf ((hcls _ _ (hdom _)).trans hD)

open Classical in
/-- **The signs of the empty rectangles.**  With one orbit for every rectangle, signs for the
discs of index one and cancelling broken pairs in each class of index two between different
states, the orientation gives signs of the rectangles whose squares anticommute and which compute
the signed counts of the classes that avoid any set of squares. -/
theorem exists_rectangleSigns (hJ : A.IsPath J)
    (hone : ∀ (r : EmptyRectB n) (φ : GridClass n r.src r.tgt) (f : AngleTorus → ℤ),
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → cellValue n f = r.rect.chain →
        (unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
          (torus (range ∘ vertical n)) (gridGenerators n r.src : SymmetricProductSpace AngleTorus n)
          (gridGenerators n r.tgt) φ).ncard = 1)
    (hsign : ∀ (x y : State n) (φ : GridClass n x y),
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
      ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
          (torus (range ∘ vertical n)) (gridGenerators n x : SymmetricProductSpace AngleTorus n)
          (gridGenerators n y) φ,
        o.diskSign (x := gridGenerators n x) (y := gridGenerators n y) J φ O = 1 ∨
          o.diskSign (x := gridGenerators n x) (y := gridGenerators n y) J φ O = -1)
    (hpairs : ∀ (x z : State n) (χ : GridClass n x z), x ≠ z →
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) χ 2 →
      ∑ᶠ t : {t : Σ y, GridClass n x y × GridClass n y z //
          IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) t.2.1 1 ∧
            IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) t.2.2 1 ∧
            juxtapose t.2.1 t.2.2 = χ},
        classCount o J t.1.2.1 * classCount o J t.1.2.2 = 0) :
    ∃ σ : EmptyRectB n → ℤˣ,
      (∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
        r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
        juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup →
          σ r₁ * σ r₂ = -(σ r₁' * σ r₂')) ∧
      ∀ (x y : State n) (Q : Set (Fin n × Fin n))
        (P : GridClass n x y → Prop),
        (∀ φ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
          (P φ ↔ IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 ∧
            ∀ p ∈ Q, cellValue n f p = 0)) →
        o.signedCount J (gridGenerators n x) (gridGenerators n y) P =
          ∑ r ∈ Finset.univ.filter
              (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ ∀ p ∈ Q, r.rect.chain p = 0),
            (σ r : ℤ) := by
  have hex : ∀ r : EmptyRectB n, ∃ s : ℤˣ, ∀ (φ : GridClass n r.src r.tgt) f,
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → cellValue n f = r.rect.chain →
        classCount o J φ = s := by
    intro r
    obtain ⟨φ₀, hφ₀⟩ := exists_class_cellValue_eq_chain r
    obtain ⟨f₀, hf₀⟩ := exists_isDomain φ₀
    have hu : IsUnit (classCount o J φ₀) := by
      obtain ⟨O, hO⟩ := Set.ncard_eq_one.1 (hone r φ₀ f₀ hf₀ (hφ₀ f₀ hf₀))
      refine Int.isUnit_iff.2 ?_
      unfold classCount
      rw [hO, finsum_mem_singleton]
      exact hsign _ _ φ₀ (isMaslovIndex_one_of_chain G hn r hf₀ (hφ₀ f₀ hf₀)) O
        (hO.ge (mem_singleton O))
    refine ⟨hu.unit, fun φ f hf hval => ?_⟩
    rw [eq_of_isDomain_torusDiagram G hn hf hf₀ (hval.trans (hφ₀ f₀ hf₀).symm)]
    exact hu.unit_spec.symm
  choose σ hσ₀ using hex
  have hσ : ∀ r x y, r.src = x → r.tgt = y → ∀ (φ : GridClass n x y) f,
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → cellValue n f = r.rect.chain →
        classCount o J φ = σ r := by
    rintro r _ _ rfl rfl φ f hf hval
    exact hσ₀ r φ f hf hval
  refine ⟨σ, fun r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 => ?_, fun x y Q P hP =>
    sum_classCount G hn hJ hσ (fun D => ∀ p ∈ Q, D p = 0) P hP⟩
  -- the square of the rectangles, as a class of index two
  have hne : r₁ ≠ r₁' := fun e => by simp [e] at h6
  have hz : r₂.tgt ≠ r₁.src := fun e =>
    hne (_root_.Grid.eq_of_juxt_eq_of_tgt_eq_src h1 h2 h3 e (by rw [← h4, e, h3]) h5)
  set x := r₁.src
  set z := r₂.tgt
  have hflip : _root_.Grid.flipPair (r₁, r₂) = (r₁', r₂') :=
    ((_root_.Grid.eq_flipPair_of_juxt_eq (q := (r₁, r₂)) (q' := (r₁', r₂')) ⟨h1, hz⟩ h2 h3.symm
      h4.symm h5.symm).resolve_left fun e => hne (congrArg Prod.fst e).symm).symm
  have hmid : r₁'.tgt ≠ r₁.tgt := by
    have h := _root_.Grid.flipPair_snd_src_ne (q := (r₁, r₂)) ⟨h1, hz⟩
    rwa [hflip, ← h2, ← h1] at h
  obtain ⟨φ₁, hφ₁⟩ := exists_class_chain r₁ (x := x) (y := r₁.tgt) rfl rfl
  obtain ⟨ψ₁, hψ₁⟩ := exists_class_chain r₂ (x := r₁.tgt) (y := z) h1.symm rfl
  obtain ⟨φ₂, hφ₂⟩ := exists_class_chain r₁' (x := x) (y := r₁'.tgt) h3.symm rfl
  obtain ⟨ψ₂, hψ₂⟩ := exists_class_chain r₂' (x := r₁'.tgt) (y := z) h2.symm h4.symm
  obtain ⟨f₁, hf₁⟩ := exists_isDomain φ₁
  obtain ⟨g₁, hg₁⟩ := exists_isDomain ψ₁
  obtain ⟨f₂, hf₂⟩ := exists_isDomain φ₂
  obtain ⟨g₂, hg₂⟩ := exists_isDomain ψ₂
  have hgen : ∀ w : State n, (gridGenerators n w : SymmetricProductSpace AngleTorus n) ∈
      torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n) := fun w => (gridGenerators n w).2
  have hd₁ := isDomain_juxtapose (hgen x) (hgen r₁.tgt) (hgen z) hf₁ hg₁
  have hd₂ := isDomain_juxtapose (hgen x) (hgen r₁'.tgt) (hgen z) hf₂ hg₂
  have hval : ∀ f g : AngleTorus → ℤ, cellValue n (f + g) = cellValue n f + cellValue n g :=
    fun _ _ => rfl
  set χ := juxtapose φ₁ ψ₁
  have hχ : juxtapose φ₂ ψ₂ = χ := eq_of_isDomain_torusDiagram G hn hd₂ hd₁ (by
    rw [hval, hval, hφ₁ f₁ hf₁, hψ₁ g₁ hg₁, hφ₂ f₂ hf₂, hψ₂ g₂ hg₂]
    exact h5.symm)
  have hindex : ∀ (r : EmptyRectB n) (a b : State n) (φ : GridClass n a b) f, r.src = a →
      r.tgt = b → IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
      cellValue n f = r.rect.chain →
        IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 := by
    rintro r _ _ φ f rfl rfl hf hv
    exact isMaslovIndex_one_of_chain G hn r hf hv
  have hi₁ := hindex r₁ x _ φ₁ f₁ rfl rfl hf₁ (hφ₁ f₁ hf₁)
  have hj₁ := hindex r₂ _ z ψ₁ g₁ h1.symm rfl hg₁ (hψ₁ g₁ hg₁)
  have hi₂ := hindex r₁' x _ φ₂ f₂ h3.symm rfl hf₂ (hφ₂ f₂ hf₂)
  have hj₂ := hindex r₂' _ z ψ₂ g₂ h2.symm h4.symm hg₂ (hψ₂ g₂ hg₂)
  set D := torusDiagram G hn
  have h0 := hpairs x z χ hz.symm ((isMaslovIndex_juxtapose D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (hgen x) (hgen r₁.tgt) (hgen z) hi₁ hj₁ 2).2 (by norm_num))
  rw [finsum_eq_sum_of_support_subset _ (s := {⟨⟨r₁.tgt, φ₁, ψ₁⟩, hi₁, hj₁, rfl⟩,
      ⟨⟨r₁'.tgt, φ₂, ψ₂⟩, hi₂, hj₂, hχ⟩}) ?_,
    Finset.sum_pair (fun e => hmid (congrArg (fun t => t.1.1) e).symm)] at h0
  · dsimp only at h0
    rw [hσ r₁ _ _ rfl rfl φ₁ f₁ hf₁ (hφ₁ f₁ hf₁), hσ r₂ _ _ h1.symm rfl ψ₁ g₁ hg₁ (hψ₁ g₁ hg₁),
      hσ r₁' _ _ h3.symm rfl φ₂ f₂ hf₂ (hφ₂ f₂ hf₂),
      hσ r₂' _ _ h2.symm h4.symm ψ₂ g₂ hg₂ (hψ₂ g₂ hg₂)] at h0
    exact Units.ext (by push_cast; linarith)
  · rintro ⟨⟨y, φ, ψ⟩, hi, hj, hjux⟩ hsupp
    obtain ⟨hc, hc'⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 hsupp)
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    obtain ⟨a, has, hat, haD⟩ := exists_rect_of_classCount_ne_zero G hn hJ hi hc hf
    obtain ⟨b, hbs, hbt, hbD⟩ := exists_rect_of_classCount_ne_zero G hn hJ hj hc' hg
    have hd := isDomain_juxtapose (hgen x) (hgen y) (hgen z) hf hg
    have hjuxt : juxt a b = juxt r₁ r₂ := by
      have e : cellValue n (f + g) = cellValue n (f₁ + g₁) := funext fun p =>
        (hjux ▸ hd).eqOn hd₁ (squareCentre_notMem p.1 p.2)
      rw [hval, hval, ← haD, ← hbD, hφ₁ f₁ hf₁, hψ₁ g₁ hg₁] at e
      exact e
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    have hcase : (y = r₁.tgt ∧ a = r₁ ∧ b = r₂) ∨ (y = r₁'.tgt ∧ a = r₁' ∧ b = r₂') := by
      rcases _root_.Grid.eq_flipPair_of_juxt_eq (q := (r₁, r₂)) (q' := (a, b)) ⟨h1, hz⟩
        (hat.trans hbs.symm) has hbt hjuxt with e | e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Or.inl ⟨hat.symm, rfl, rfl⟩
      · rw [hflip] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Or.inr ⟨hat.symm, rfl, rfl⟩
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left
      obtain rfl : φ = φ₁ :=
        eq_of_isDomain_torusDiagram G hn hf hf₁ (haD.symm.trans (hφ₁ f₁ hf₁).symm)
      obtain rfl : ψ = ψ₁ :=
        eq_of_isDomain_torusDiagram G hn hg hg₁ (hbD.symm.trans (hψ₁ g₁ hg₁).symm)
      rfl
    · right
      obtain rfl : φ = φ₂ :=
        eq_of_isDomain_torusDiagram G hn hf hf₂ (haD.symm.trans (hφ₂ f₂ hf₂).symm)
      obtain rfl : ψ = ψ₂ :=
        eq_of_isDomain_torusDiagram G hn hg hg₂ (hbD.symm.trans (hψ₂ g₂ hg₂).symm)
      rfl

end FarFloer.Signs

end
