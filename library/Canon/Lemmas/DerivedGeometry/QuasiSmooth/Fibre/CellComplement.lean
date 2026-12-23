import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Instances

/-!
# Acyclic complements in extensions by odd cells

Let `φ : U → E` be a map of commutative dg algebras and `I` an ideal of `U`.  A complement is a
subcomplex `M` of `E`, stable under `U` and killed by the maps that kill `I` and some cells, that
meets `U` in `I`, spans `E` with `U` and is acyclic: then `E` computes `U ⧸ I`.  Adjoining an odd
cell that bounds an element `t` regular modulo `I` gives a complement for `I + (t)`.

* `DerivedGeometry.IsCellComplement`: the property;
* `DerivedGeometry.IsCellComplement.of_iso`: invariance under isomorphisms;
* `DerivedGeometry.IsCellComplement.oddCell`: the step by one cell.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {U E E' : CommDGAlgCat.{u} k}

/-- `M` is an acyclic complement of `U` in `E` modulo `I`, killed by maps that kill `I` and `s`. -/
structure IsCellComplement (φ : U ⟶ E) (I : Ideal U.obj.carrier) (s : Set E.obj.carrier)
    (M : Submodule k E.obj.carrier) : Prop where
  d_mem : ∀ x ∈ M, E.obj.d x ∈ M
  map_mul_mem : ∀ a, ∀ x ∈ M, φ.hom.toAlgHom a * x ∈ M
  map_mem_iff : ∀ a, φ.hom.toAlgHom a ∈ M ↔ a ∈ I
  exists_sub_mem : ∀ x, ∃ a, x - φ.hom.toAlgHom a ∈ M
  exists_bound : ∀ x ∈ M, E.obj.d x = 0 → ∃ q ∈ M, E.obj.d q = x
  killed : ∀ {S : CommDGAlgCat.{u} k} (T : E ⟶ S),
    (∀ a ∈ I, T.hom.toAlgHom (φ.hom.toAlgHom a) = 0) → (∀ x ∈ s, T.hom.toAlgHom x = 0) →
      ∀ x ∈ M, T.hom.toAlgHom x = 0

namespace IsCellComplement

variable {φ : U ⟶ E} {I : Ideal U.obj.carrier} {s : Set E.obj.carrier}
  {M : Submodule k E.obj.carrier}

/-- Complements are carried by isomorphisms. -/
theorem of_iso (hM : IsCellComplement φ I s M) (i : E ≅ E') {s' : Set E'.obj.carrier}
    (hs : i.hom.hom.toAlgHom '' s ⊆ s') :
    IsCellComplement (φ ≫ i.hom) I s' (M.map i.hom.hom.toAlgHom.toLinearMap) := by
  have hinv : ∀ x, i.inv.hom.toAlgHom (i.hom.hom.toAlgHom x) = x := fun x =>
    congrArg (fun g : E ⟶ E => g.hom.toAlgHom x) i.hom_inv_id
  have hhom : ∀ x, i.hom.hom.toAlgHom (i.inv.hom.toAlgHom x) = x := fun x =>
    congrArg (fun g : E' ⟶ E' => g.hom.toAlgHom x) i.inv_hom_id
  have hmem : ∀ x, x ∈ M.map i.hom.hom.toAlgHom.toLinearMap ↔ i.inv.hom.toAlgHom x ∈ M := by
    refine fun x => ⟨?_, fun hx => ⟨_, hx, hhom x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hinv y).symm ▸ hy
  have hφ : ∀ a, i.inv.hom.toAlgHom ((φ ≫ i.hom).hom.toAlgHom a) = φ.hom.toAlgHom a := fun a =>
    hinv (φ.hom.toAlgHom a)
  refine ⟨fun x hx => ?_, fun a x hx => ?_, fun a => ?_, fun x => ?_, fun x hx hd => ?_,
    fun T hI hT x hx => ?_⟩
  · rw [hmem, i.inv.hom.map_d]
    exact hM.d_mem _ ((hmem x).1 hx)
  · rw [hmem, map_mul, hφ]
    exact hM.map_mul_mem a _ ((hmem x).1 hx)
  · rw [hmem, hφ]
    exact hM.map_mem_iff a
  · obtain ⟨a, ha⟩ := hM.exists_sub_mem (i.inv.hom.toAlgHom x)
    exact ⟨a, by rwa [hmem, map_sub, hφ]⟩
  · obtain ⟨q, hq, hdq⟩ := hM.exists_bound _ ((hmem x).1 hx)
      (by rw [← i.inv.hom.map_d, hd, map_zero])
    refine ⟨i.hom.hom.toAlgHom q, ⟨q, hq, rfl⟩, ?_⟩
    rw [← i.hom.hom.map_d, hdq, hhom]
  · obtain ⟨y, hy, rfl⟩ := hx
    exact hM.killed (i.hom ≫ T) hI (fun z hz => hT _ (hs ⟨z, hz, rfl⟩)) y hy

/-- **The step by one cell.** An odd cell that bounds an element regular modulo `I` gives a
complement modulo the ideal with that element. -/
theorem oddCell (hM : IsCellComplement φ I s M) {ψ : E ⟶ E'} {t : U.obj.carrier}
    {e : E'.obj.carrier} (h : IsOddCell ψ.hom (φ.hom.toAlgHom t) e) (ht : U.obj.d t = 0)
    (ht₀ : t ∈ U.obj.deg 0) (hcomm : ∀ a, a * t = t * a) (hreg : ∀ a, t * a ∈ I → a ∈ I) :
    ∃ M', IsCellComplement (φ ≫ ψ) (Ideal.span {t} ⊔ I) (insert e (ψ.hom.toAlgHom '' s)) M' := by
  let φ' : U.obj.carrier →ₐ[k] E.obj.carrier := φ.hom.toAlgHom
  have hdtb : ∀ b, U.obj.d (t * b) = t * U.obj.d b := fun b => by
    rw [U.obj.d_mul b ht₀, ht, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
  have hdfq : ∀ q, E.obj.d (φ' t * q) = φ' t * E.obj.d q := fun q => by
    rw [E.obj.d_mul q h.base_mem, ← φ.hom.map_d, ht, map_zero, zero_mul, zero_add,
      Int.negOnePow_zero, Units.val_one, one_smul]
  let N : Submodule k E.obj.carrier :=
    M ⊔ LinearMap.range (φ'.toLinearMap ∘ₗ LinearMap.mulLeft k t)
  have hN : ∀ {x}, x ∈ N ↔ ∃ m ∈ M, ∃ b, m + φ' (t * b) = x := by
    intro x
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨m, hm, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨m, hm, b, rfl⟩
    · rintro ⟨m, hm, b, rfl⟩
      exact ⟨m, hm, _, ⟨b, rfl⟩, rfl⟩
  have hft : ∀ x, φ' t * x ∈ N := fun x => by
    obtain ⟨a, ha⟩ := hM.exists_sub_mem x
    exact hN.2 ⟨_, hM.map_mul_mem t _ ha, a, by rw [mul_sub, map_mul, sub_add_cancel]⟩
  let M' : Submodule k E'.obj.carrier := N.map ψ.hom.toAlgHom.toLinearMap ⊔
    LinearMap.range (LinearMap.mulLeft k e ∘ₗ ψ.hom.toAlgHom.toLinearMap)
  have hmem : ∀ {c}, c ∈ M' ↔ h.fst c ∈ N := by
    intro c
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
      exact (h.fst_apply x y).symm ▸ hx
    · rw [← h.map_fst_add_gen_mul_snd c]
      exact Submodule.add_mem_sup ⟨_, hc, rfl⟩ ⟨_, rfl⟩
  have hinc : ∀ a, h.fst ((φ ≫ ψ).hom.toAlgHom a) = φ' a := fun a => h.fst_map (φ' a)
  refine ⟨M', fun c hc => ?_, fun a c hc => ?_, fun a => ?_, fun c => ?_, fun c hc hd => ?_,
    fun T hI hT c hc => ?_⟩
  · rw [hmem, h.fst_d]
    refine add_mem ?_ (hft _)
    obtain ⟨m, hm, b, hx⟩ := hN.1 (hmem.1 hc)
    rw [← hx, map_add, ← φ.hom.map_d, hdtb]
    exact hN.2 ⟨_, hM.d_mem m hm, _, rfl⟩
  · obtain ⟨m, hm, b, hx⟩ := hN.1 (hmem.1 hc)
    rw [hmem, h.fst_mul, hinc, ← hx, mul_add, ← map_mul, ← mul_assoc, hcomm, mul_assoc]
    exact hN.2 ⟨_, hM.map_mul_mem a m hm, _, rfl⟩
  · rw [hmem, hinc, hN, Submodule.mem_sup]
    constructor
    · rintro ⟨m, hm, b, hx⟩
      refine ⟨t * b, ?_, a - t * b, ?_, add_sub_cancel _ _⟩
      · exact hcomm b ▸ Ideal.mul_mem_left _ b (Ideal.mem_span_singleton_self t)
      · rw [← hM.map_mem_iff, map_sub]
        change φ' a - φ' (t * b) ∈ M
        rwa [← hx, add_sub_cancel_right]
    · rintro ⟨p, hp, z, hz, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      exact ⟨_, (hM.map_mem_iff z).2 hz, b, by rw [hcomm b, map_add, add_comm]⟩
  · obtain ⟨a, ha⟩ := hM.exists_sub_mem (h.fst c)
    refine ⟨a, hmem.2 ?_⟩
    rw [map_sub, hinc]
    exact Submodule.mem_sup_left ha
  · obtain ⟨m, hm, b, hx⟩ := hN.1 (hmem.1 hc)
    have hf := (h.fst_d c).symm.trans (by rw [hd, map_zero])
    have hs := (h.snd_d c).symm.trans (by rw [hd, map_zero])
    rw [neg_eq_zero] at hs
    obtain ⟨a, ha⟩ := hM.exists_sub_mem (h.snd c + E.obj.d (φ' b))
    have key : E.obj.d m + φ' t * (h.snd c + E.obj.d (φ' b)) = 0 := by
      rw [← hf, ← hx, map_add, mul_add, map_mul φ', hdfq]
      abel
    have hta : φ' (t * a) ∈ M := by
      have : φ' (t * a) = -(E.obj.d m + φ' t * (h.snd c + E.obj.d (φ' b) - φ' a)) := by
        rw [map_mul, mul_sub, ← add_sub_assoc, key, zero_sub, neg_neg]
      rw [this]
      exact neg_mem (add_mem (hM.d_mem m hm) (hM.map_mul_mem t _ ha))
    have hy : h.snd c + E.obj.d (φ' b) ∈ M := by
      simpa [φ'] using add_mem ha ((hM.map_mem_iff a).2 (hreg a ((hM.map_mem_iff _).1 hta)))
    obtain ⟨q, hq, hdq⟩ := hM.exists_bound _ hy (by rw [map_add, hs, E.obj.d_d, add_zero])
    obtain ⟨p, hp, hdp⟩ := hM.exists_bound (m + φ' t * q) (add_mem hm (hM.map_mul_mem t q hq))
      (by rw [map_add, hdfq, hdq, key])
    refine ⟨ψ.hom.toAlgHom p + e * ψ.hom.toAlgHom (φ' b - q), hmem.2 ?_, h.ext ?_ ?_⟩
    · rw [h.fst_apply]
      exact Submodule.mem_sup_left hp
    · rw [h.fst_d, h.fst_apply, h.snd_apply, hdp, ← hx, mul_sub, map_mul φ']
      abel
    · rw [h.snd_d, h.snd_apply, map_sub, hdq]
      abel
  · obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨m, hm, b, rfl⟩ := hN.1 hx
    have h₁ : T.hom.toAlgHom (ψ.hom.toAlgHom m) = 0 :=
      hM.killed (ψ ≫ T) (fun a ha => hI a (Submodule.mem_sup_right ha))
        (fun z hz => hT _ (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)) m hm
    have h₂ : T.hom.toAlgHom (ψ.hom.toAlgHom (φ' (t * b))) = 0 :=
      hI _ (Submodule.mem_sup_left (hcomm b ▸
        Ideal.mul_mem_left _ b (Ideal.mem_span_singleton_self t)))
    show T.hom.toAlgHom (ψ.hom.toAlgHom (m + φ' (t * b)) + e * ψ.hom.toAlgHom y) = 0
    rw [map_add ψ.hom.toAlgHom, map_add T.hom.toAlgHom, map_add T.hom.toAlgHom,
      map_mul T.hom.toAlgHom, hT e (Set.mem_insert _ _), zero_mul, h₁, h₂, add_zero, add_zero]

end IsCellComplement

end DerivedGeometry
