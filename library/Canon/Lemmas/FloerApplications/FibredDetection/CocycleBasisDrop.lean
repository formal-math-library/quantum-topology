/-
A disc component of the germ dropped from a cocycle basis.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.CocycleBasis

/-!
# Dropping disc components from a cocycle basis

If a connected part of the germ of a cocycle basis lies in a simply connected subset and is joined
to the rest of the germ, one of the paths joins the two, and the other paths continued along it
are a basis relative to the rest: this is the collapse of an edge.

## Main results

* `FarFloer.FibredDetection.IsCocycleBasis.exists_drop`
* `FarFloer.FibredDetection.IsCocycleBasis.exists_drop_biUnion`
-/

open Set Topology unitInterval VanKampen

noncomputable section

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {S A D T : Set X} {ι : Type*} {a b : ι → X}
  {e : ∀ i, Path (a i) (b i)}

/-- One of the paths of a basis leads from a separated part of the germ to the rest. -/
private theorem exists_link (he : IsCocycleBasis S (A ∪ D) e) (hAD : Disjoint A D)
    (hsep : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ A ∪ D) → (∀ t, p t ∈ A) ∨ ∀ t, p t ∈ D)
    (hlink : ∃ x ∈ D, ∃ y ∈ A, JoinedIn S x y) :
    ∃ j, (a j ∈ D ∧ b j ∈ A) ∨ (a j ∈ A ∧ b j ∈ D) := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hlink
  by_contra! hno
  let f : X → Multiplicative ℤ := fun z => if z ∈ D then Multiplicative.ofAdd 1 else 1
  have hsame : ∀ {u v : X}, (u ∈ D ↔ v ∈ D) → (f u)⁻¹ * f v = 1 := fun {u v} h => by
    simp only [f]
    by_cases hu : u ∈ D
    · simp [hu, h.1 hu]
    · simp [hu, mt h.2 hu]
  have hA : ∀ z ∈ A, z ∉ D := fun z hz => Set.disjoint_left.1 hAD hz
  have := he.eq_of_eq _ _ (isCocycleOn_increment S f)
    (isCocycleOn_increment S fun _ => (1 : Multiplicative ℤ))
    (fun {u v} p hp => by
      show (f u)⁻¹ * f v = _
      rw [inv_one, one_mul]
      refine hsame ?_
      rcases hsep p hp with h | h
      · exact iff_of_false (hA _ (by simpa using h 0)) (hA _ (by simpa using h 1))
      · exact iff_of_true (by simpa using h 0) (by simpa using h 1))
    (fun i => by
      show (f (a i))⁻¹ * f (b i) = _
      rw [inv_one, one_mul]
      refine hsame ⟨fun ha => ?_, fun hb => ?_⟩
      · exact (he.ends i).2.resolve_left ((hno i).1 ha)
      · exact (he.ends i).1.resolve_left fun ha => (hno i).2 ha hb)
    hxy.somePath hxy.somePath_mem (Or.inr hx) (Or.inl hy)
  simp [f, hx, hA y hy] at this

/-- The paths of a basis may be numbered anew. -/
theorem IsCocycleBasis.comp_equiv (he : IsCocycleBasis S A e) {ι' : Type*} (eqv : ι' ≃ ι) :
    IsCocycleBasis S A fun i => e (eqv i) where
  mem i := he.mem (eqv i)
  ends i := he.ends (eqv i)
  joined := he.joined
  exists_extension {G} _ Φ hΦ g := by
    obtain ⟨Ψ, hΨ, hΨA, hΨe⟩ := he.exists_extension Φ hΦ (g ∘ eqv.symm)
    exact ⟨Ψ, hΨ, hΨA, fun i => (hΨe (eqv i)).trans (congrArg g (eqv.symm_apply_apply i))⟩
  eq_of_eq {G} _ Ψ Ψ' hΨ hΨ' hA hi := by
    refine he.eq_of_eq Ψ Ψ' hΨ hΨ' hA fun i => ?_
    obtain ⟨k, rfl⟩ := eqv.surjective i
    exact hi k

/-- **A disc component of the germ dropped.** -/
theorem IsCocycleBasis.exists_drop (he : IsCocycleBasis S (A ∪ D) e) (hAS : A ∪ D ⊆ S)
    (hAD : Disjoint A D)
    (hsep : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ A ∪ D) → (∀ t, p t ∈ A) ∨ ∀ t, p t ∈ D)
    (hD : IsPathConnected D) (hDT : D ⊆ T) (hTS : T ⊆ S) [SimplyConnectedSpace ↥T]
    (hlink : ∃ x ∈ D, ∃ y ∈ A, JoinedIn S x y) :
    ∃ (j : ι) (a' b' : {i // i ≠ j} → X) (e' : ∀ i, Path (a' i) (b' i)),
      IsCocycleBasis S A e' := by
  classical
  obtain ⟨j, hj⟩ := exists_link he hAD hsep hlink
  -- the path across, from the part to the rest
  obtain ⟨d₀, b₀, c, hd₀, hb₀, hcS, hc⟩ : ∃ (d₀ b₀ : X) (c : Path d₀ b₀), d₀ ∈ D ∧ b₀ ∈ A ∧
      (∀ t, c t ∈ S) ∧ ∀ {G : Type} [Group G] {Ψ : ∀ x y : X, Path x y → G},
        IsCocycleOn S Ψ → (Ψ _ _ (e j) = 1 → Ψ _ _ c = 1) ∧
          ∀ {Ψ' : ∀ x y : X, Path x y → G}, IsCocycleOn S Ψ' → ∀ u : X → G,
            (u d₀)⁻¹ * Ψ _ _ c * u b₀ = Ψ' _ _ c →
              (u (a j))⁻¹ * Ψ _ _ (e j) * u (b j) = Ψ' _ _ (e j) := by
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨_, _, e j, ha, hb, he.mem j, fun {G} _ {Ψ} _ => ⟨id, fun {Ψ'} _ u h => h⟩⟩
    · refine ⟨_, _, (e j).symm, hb, ha, Path.symm_mem (he.mem j),
        fun {G} _ {Ψ} hΨ => ⟨fun h => ?_, fun {Ψ'} hΨ' u h => ?_⟩⟩
      · rw [hΨ.symm _ (he.mem j), h, inv_one]
      · rw [hΨ.symm _ (he.mem j), hΨ'.symm _ (he.mem j)] at h
        apply inv_injective
        rw [← h]
        group
  have hDS : ∀ z ∈ D, z ∈ S := fun z hz => hAS (Or.inr hz)
  have hnA : ∀ z ∈ D, z ∉ A := fun z hz => Set.disjoint_right.1 hAD hz
  -- every point of the germ is continued to the rest
  have hη : ∀ z ∈ A ∪ D, ∃ (r : X) (η : Path z r), r ∈ A ∧ (∀ t, η t ∈ S) ∧
      ((z ∈ A ∧ ∀ t, η t = z) ∨ ∃ p : Path z d₀, (∀ t, p t ∈ D) ∧
        ∀ {G : Type} [Group G] {Ψ : ∀ x y : X, Path x y → G},
          IsCocycleOn S Ψ → Ψ _ _ η = Ψ _ _ p * Ψ _ _ c) := by
    rintro z (hz | hz)
    · exact ⟨z, Path.refl z, hz, fun _ => hAS (Or.inl hz), Or.inl ⟨hz, fun _ => rfl⟩⟩
    · have hp := hD.joinedIn z hz d₀ hd₀
      exact ⟨b₀, hp.somePath.trans c, hb₀,
        Path.trans_mem (fun t => hDS _ (hp.somePath_mem t)) hcS,
        Or.inr ⟨hp.somePath, hp.somePath_mem,
          fun {G} _ {Ψ} hΨ => hΨ.1 _ _ (fun t => hDS _ (hp.somePath_mem t)) hcS⟩⟩
  choose r η hr hηS hη using hη
  have hηA : ∀ {G : Type} [Group G] {Ψ : ∀ x y : X, Path x y → G}, IsCocycleOn S Ψ →
      ∀ z (hz : z ∈ A ∪ D), z ∈ A → Ψ _ _ (η z hz) = 1 := fun {G} _ {Ψ} hΨ z hz hzA => by
    rcases hη z hz with ⟨-, h⟩ | ⟨p, hp, -⟩
    · rw [congr_of_forall_eq Ψ (η z hz) (Path.refl z) h, hΨ.refl (hAS hz)]
    · exact absurd hzA (hnA z (by simpa using hp 0))
  have hηD : ∀ {G : Type} [Group G] {Ψ : ∀ x y : X, Path x y → G}, IsCocycleOn S Ψ →
      ∀ z (hz : z ∈ A ∪ D) (p : Path z d₀), (∀ t, p t ∈ D) →
        Ψ _ _ (η z hz) = Ψ _ _ p * Ψ _ _ c := fun {G} _ {Ψ} hΨ z hz p hp => by
    rcases hη z hz with ⟨h, -⟩ | ⟨p', hp', h⟩
    · exact absurd h (hnA z (by simpa using hp 0))
    · rw [h hΨ, cocycle_eq_of_simplyConnected hΨ hTS (fun t => hDT (hp' t))
        fun t => hDT (hp t)]
  let e' : ∀ i : {i // i ≠ j}, Path (r _ (he.ends i).1) (r _ (he.ends i).2) := fun i =>
    (η _ (he.ends i).1).symm.trans ((e i).trans (η _ (he.ends i).2))
  have hval : ∀ {G : Type} [Group G] {Ψ : ∀ x y : X, Path x y → G}, IsCocycleOn S Ψ → ∀ i,
      Ψ _ _ (e' i) = (Ψ _ _ (η _ (he.ends i).1))⁻¹ *
        (Ψ _ _ (e i) * Ψ _ _ (η _ (he.ends i).2)) := fun {G} _ {Ψ} hΨ i => by
    rw [hΨ.1 _ _ (Path.symm_mem (hηS _ _)) (Path.trans_mem (he.mem i) (hηS _ _)),
      hΨ.1 _ _ (he.mem i) (hηS _ _), hΨ.symm _ (hηS _ _)]
  refine ⟨j, _, _, e', ⟨fun i => Path.trans_mem (Path.symm_mem (hηS _ _))
    (Path.trans_mem (he.mem i) (hηS _ _)), fun i => ⟨hr _ _, hr _ _⟩, fun x hx => ?_, ?_, ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := he.joined x hx
    exact ⟨r y hy, hr y hy, hxy.trans ⟨η y hy, hηS y hy⟩⟩
  · intro G _ Φ hΦ g
    let Φ' : ∀ x y : X, Path x y → G := fun x y p => if x ∈ A then Φ x y p else 1
    have hΦ' : IsCocycleOn (A ∪ D) Φ' := by
      refine ⟨fun {x y z} p q hp hq => ?_, fun {x y} p q hp hq hpq => ?_⟩
      · rcases hsep _ (Path.trans_mem hp hq) with h | h
        · have hp' : ∀ t, p t ∈ A := fun t => ((hsep p hp).resolve_right fun h' =>
            hnA _ (by simpa using h' 0) (by simpa using h 0)) t
          have hq' : ∀ t, q t ∈ A := fun t => ((hsep q hq).resolve_right fun h' =>
            hnA _ (by simpa using h' 1) (by simpa using h 1)) t
          have hy : y ∈ A := by simpa using hp' 1
          simp only [Φ', if_pos (show x ∈ A by simpa using h 0), if_pos hy]
          exact hΦ.1 p q hp' hq'
        · have hy : y ∉ A := fun hy => by
            rcases hsep q hq with h' | h'
            · exact hnA _ (by simpa using h 1) (by simpa using h' 1)
            · exact hnA _ (by simpa using h' 0) hy
          simp [Φ', hnA x (by simpa using h 0), hy]
      · by_cases hx : x ∈ A
        · simp only [Φ', if_pos hx]
          obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy
            (⟨hp, hq, hpq⟩ : p.HomotopicIn (A ∪ D) q)
          have hpA : ∀ t, p t ∈ A :=
            (hsep p hp).resolve_right fun h => hnA x (by simpa using h 0) hx
          exact (Path.HomotopicIn.of_homotopy (S := A) F fun z => ((hsep (F.evalAt z.2)
            fun v => hF (v, z.2)).resolve_right fun h =>
              hnA _ (by simpa using h 0) (hpA z.2)) z.1).cocycle_eq hΦ
        · simp [Φ', hx]
    obtain ⟨Ψ, hΨ, hΨA, hΨe⟩ := he.exists_extension Φ' hΦ'
      fun i => if h : i = j then 1 else g ⟨i, h⟩
    have hc1 : Ψ _ _ c = 1 := (hc hΨ).1 (by rw [hΨe j, dif_pos rfl])
    have hη1 : ∀ z (hz : z ∈ A ∪ D), Ψ _ _ (η z hz) = 1 := fun z hz => by
      rcases hη z hz with ⟨h, -⟩ | ⟨p, hp, -⟩
      · exact hηA hΨ z hz h
      · rw [hηD hΨ z hz p hp, hΨA p fun t => Or.inr (hp t), hc1, mul_one]
        exact if_neg (hnA z (by simpa using hp 0))
    refine ⟨Ψ, hΨ, fun p hp => (hΨA p fun t => Or.inl (hp t)).trans
      (if_pos (by simpa using hp 0)), fun i => ?_⟩
    rw [hval hΨ, hη1, hη1, hΨe i, dif_neg i.2]
    simp
  · intro G _ Ψ Ψ' hΨ hΨ' hA hie x y p hp hx hy
    let u : X → G := fun z => if hz : z ∈ A ∪ D then
      Ψ _ _ (η z hz) * (Ψ' _ _ (η z hz))⁻¹ else 1
    have hu : ∀ z (hz : z ∈ A ∪ D), u z = Ψ _ _ (η z hz) * (Ψ' _ _ (η z hz))⁻¹ :=
      fun z hz => dif_pos hz
    have hu1 : ∀ z ∈ A, u z = 1 := fun z hz => by
      rw [hu z (Or.inl hz), hηA hΨ z (Or.inl hz) hz, hηA hΨ' z (Or.inl hz) hz]
      group
    have key := he.eq_of_eq _ Ψ' ((hΨ.gauge u)) hΨ'
      (fun {v w} q hq => by
        show (u v)⁻¹ * Ψ _ _ q * u w = Ψ' _ _ q
        rcases hsep q hq with h | h
        · rw [hu1 v (by simpa using h 0), hu1 w (by simpa using h 1), inv_one, one_mul, mul_one,
            hA q h]
        · obtain ⟨pw, hpw⟩ : ∃ pw : Path w d₀, ∀ t, pw t ∈ D :=
            ⟨_, (hD.joinedIn w (by simpa using h 1) d₀ hd₀).somePath_mem⟩
          have hv : v ∈ A ∪ D := Or.inr (by simpa using h 0)
          have hw : w ∈ A ∪ D := Or.inr (by simpa using h 1)
          rw [hu v hv, hu w hw, hηD hΨ v hv (q.trans pw) (Path.trans_mem h hpw),
            hηD hΨ w hw pw hpw, hηD hΨ' v hv (q.trans pw) (Path.trans_mem h hpw),
            hηD hΨ' w hw pw hpw,
            hΨ.1 _ _ (fun t => hDS _ (h t)) (fun t => hDS _ (hpw t)),
            hΨ'.1 _ _ (fun t => hDS _ (h t)) (fun t => hDS _ (hpw t))]
          group)
      (fun i => by
        show (u (a i))⁻¹ * Ψ _ _ (e i) * u (b i) = Ψ' _ _ (e i)
        rcases eq_or_ne i j with rfl | hij
        · refine (hc hΨ).2 hΨ' u ?_
          rw [hu d₀ (Or.inr hd₀), hu1 b₀ hb₀,
            hηD hΨ d₀ (Or.inr hd₀) (Path.refl d₀) (fun _ => hd₀),
            hηD hΨ' d₀ (Or.inr hd₀) (Path.refl d₀) (fun _ => hd₀), hΨ.refl (hDS _ hd₀),
            hΨ'.refl (hDS _ hd₀)]
          group
        · have h := hie ⟨i, hij⟩
          rw [hval hΨ, hval hΨ', inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq] at h
          rw [hu _ (he.ends i).1, hu _ (he.ends i).2, h]
          group)
      p hp (Or.inl hx) (Or.inl hy)
    have key' : (u x)⁻¹ * Ψ _ _ p * u y = Ψ' _ _ p := key
    rwa [hu1 x hx, hu1 y hy, inv_one, one_mul, mul_one] at key'

/-- **Disc components of the germ dropped.** -/
theorem IsCocycleBasis.exists_drop_biUnion {κ : Type*} {D T : κ → Set X} (t : Finset κ)
    (he : ∃ (n : ℕ) (a b : Fin n → X) (e : ∀ i, Path (a i) (b i)),
      IsCocycleBasis S (A ∪ ⋃ i ∈ t, D i) e)
    (hAS : A ⊆ S) (hDT : ∀ i ∈ t, D i ⊆ T i) (hTS : ∀ i ∈ t, T i ⊆ S)
    (hT : ∀ i ∈ t, SimplyConnectedSpace ↥(T i)) (hD : ∀ i ∈ t, IsPathConnected (D i))
    (hsep : ∀ i ∈ t, ∀ {x y : X} (p : Path x y), (∀ u, p u ∈ A ∪ ⋃ k ∈ t, D k) →
      (∀ u, p u ∈ D i) ∨ ∀ u, p u ∉ D i)
    (hlink : ∀ i ∈ t, ∃ x ∈ D i, ∃ y ∈ A, JoinedIn S x y)
    (hdisj : ∀ i ∈ t, Disjoint A (D i) ∧ ∀ k ∈ t, i ≠ k → Disjoint (D k) (D i)) :
    ∃ (n : ℕ) (a b : Fin n → X) (e : ∀ i, Path (a i) (b i)), IsCocycleBasis S A e := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using he
  | insert k t hk ih =>
    have hmem := fun i (hi : i ∈ t) => Finset.mem_insert_of_mem (a := i) (b := k) hi
    have hk' := Finset.mem_insert_self k t
    obtain ⟨n, a, b, e, he⟩ := he
    rw [Finset.set_biUnion_insert, union_comm (D k), ← union_assoc] at he
    set A' := A ∪ ⋃ i ∈ t, D i
    have hsub : A' ∪ D k ⊆ A ∪ ⋃ i ∈ insert k t, D i := by
      rw [Finset.set_biUnion_insert, union_comm (D k), ← union_assoc]
    have hA'k : Disjoint A' (D k) := disjoint_union_left.2 ⟨(hdisj k hk').1,
      disjoint_iUnion₂_left.2 fun i hi =>
        (hdisj k hk').2 i (hmem i hi) fun h => hk (h ▸ hi)⟩
    have hA'S : A' ∪ D k ⊆ S := union_subset (union_subset hAS
      (iUnion₂_subset fun i hi => (hDT i (hmem i hi)).trans (hTS i (hmem i hi))))
      ((hDT k hk').trans (hTS k hk'))
    have := hT k hk'
    obtain ⟨x, hx, y, hy, hxy⟩ := hlink k hk'
    obtain ⟨j, a', b', e', he'⟩ := he.exists_drop hA'S hA'k
      (fun p hp => (hsep k hk' p fun u => hsub (hp u)).symm.imp
        (fun h u => (hp u).resolve_right (h u)) id)
      (hD k hk') (hDT k hk') (hTS k hk') ⟨x, hx, y, Or.inl hy, hxy⟩
    refine ih ⟨_, _, _, _, he'.comp_equiv (Fintype.equivFin _).symm⟩
      (fun i hi => hDT i (hmem i hi)) (fun i hi => hTS i (hmem i hi))
      (fun i hi => hT i (hmem i hi)) (fun i hi => hD i (hmem i hi))
      (fun i hi {x y} p hp => hsep i (hmem i hi) p fun u => hsub (Or.inl (hp u)))
      (fun i hi => hlink i (hmem i hi)) fun i hi =>
        ⟨(hdisj i (hmem i hi)).1, fun l hl => (hdisj i (hmem i hi)).2 l (hmem l hl)⟩

end FarFloer.FibredDetection

end
