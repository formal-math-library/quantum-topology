import Canon.Lemmas.GeometricCanonicalBasis.AffineSpaceDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagAction
import Canon.Lemmas.GeometricCanonicalBasis.FlagPoints
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.FurtherNotions.GeometricCanonicalBasis.StableFlag

/-!
# Tests for flags and for representations of a graph with a stable flag

* Over a field the flags of type `ν` are the descending chains of graded subspaces from everything
  to zero whose quotients have the dimensions `ν r i`. For the type `(i, a)` the quotient with
  number `r` is concentrated in degree `i r`, where it has the dimension `a r`.
* Over any ring there is a flag of type `ν` exactly when the `ν r` add up to `d`, the automorphisms
  act transitively on these flags, and each step has the rank of the later quotients together. A
  change of rings along an injective homomorphism keeps the vectors of a flag.
* A family over the spectrum of a field is a representation with a flag that its matrices preserve.
  Families on an open cover glue, and the steps of their flags are subsheaves.
* If every vertex belongs to one quotient and no arrow leads to an earlier one, each representation
  stabilises exactly one flag. An arrow to an earlier quotient has to vanish.
* The automorphisms act on the families, and the projection to the space of representations fulfils
  the valuative criterion for proper morphisms.
* The points of the space of representations with values in a field are the families of matrices,
  one for each arrow, and its dimension is the number of their entries. The automorphisms of the
  spaces at the vertices act by conjugation.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.StableFlagSanity

universe u

open CategoryTheory Opposite AlgebraicGeometry Module

section Flags

variable {I : Type*} {m : ℕ} {K R S : Type*} [Field K] [CommRing R] [CommRing S] {d : I → ℕ}
  {ν : Fin m → I → ℕ}

/-- Over a field a flag of type `ν` is a descending chain of graded subspaces, from everything to
zero, whose quotients have the dimensions `ν r i`. -/
theorem exists_equiv_subspaces (d : I → ℕ) (ν : Fin m → I → ℕ) :
    ∃ e : PartialFlag K d ν ≃ {F : Fin (m + 1) → ∀ i, Submodule K (Fin (d i) → K) //
        F 0 = ⊤ ∧ F (Fin.last m) = ⊥ ∧ ∀ r : Fin m, F r.succ ≤ F r.castSucc ∧
          ∀ i, finrank K (F r.castSucc i) = finrank K (F r.succ i) + ν r i},
      ∀ V, (e V).1 = V.sub :=
  ⟨{  toFun V := ⟨V.sub, funext V.sub_zero, funext V.sub_last, fun r => ⟨V.sub_succ_le r,
        fun i => (nonempty_quotient_iff_finrank (V.sub_succ_le r i)).1 (V.nonempty_quotient r i)⟩⟩
      invFun F := ⟨F.1, congrFun F.2.1, congrFun F.2.2.1, fun r => (F.2.2.2 r).1,
        fun r i => (nonempty_quotient_iff_finrank ((F.2.2.2 r).1 i)).2 ((F.2.2.2 r).2 i)⟩ },
    fun _ => rfl⟩

/-- Over a field a flag of type `(i, a)` is a descending chain of graded subspaces where the
quotient with number `r` is concentrated in degree `i r` and has the dimension `a r` there. -/
theorem exists_equiv_subspaces_single [DecidableEq I] (d : I → ℕ) (i : Fin m → I) (a : Fin m → ℕ) :
    ∃ e : PartialFlag K d (fun r => Pi.single (i r) (a r)) ≃
        {F : Fin (m + 1) → ∀ j, Submodule K (Fin (d j) → K) // F 0 = ⊤ ∧ F (Fin.last m) = ⊥ ∧
          ∀ r : Fin m, F r.succ ≤ F r.castSucc ∧ (∀ j, j ≠ i r → F r.succ j = F r.castSucc j) ∧
            finrank K (F r.castSucc (i r)) = finrank K (F r.succ (i r)) + a r},
      ∀ V, (e V).1 = V.sub := by
  obtain ⟨e, he⟩ := exists_equiv_subspaces (K := K) d fun r => Pi.single (i r) (a r)
  exact ⟨e.trans (.subtypeEquivRight fun _ => forall_isFlagOfType_iff.symm.trans
    forall_isFlagOfType_single_iff), he⟩

/-- There is a flag of type `ν` if and only if in every degree the ranks of its quotients add up to
the rank of the module. -/
theorem nonempty_iff [Nontrivial R] : Nonempty (PartialFlag R d ν) ↔ ∀ i, ∑ r, ν r i = d i := by
  refine ⟨fun ⟨V⟩ i => ?_, fun h => ⟨.ofBasis _ fun i =>
    ⟨(Pi.basisFun R _).reindex (finSigmaFinEquiv.trans (finCongr (h i))).symm, fun _ => rfl⟩⟩⟩
  obtain ⟨b, -⟩ := V.exists_basis i
  simpa using (finrank_eq_card_basis b).symm

/-- A step is everything in the degrees where the earlier quotients vanish. -/
theorem sub_eq_top (V : PartialFlag R d ν) {r : Fin (m + 1)} {i : I}
    (h : ∀ s, s.castSucc < r → ν s i = 0) : V.sub r i = ⊤ := by
  obtain ⟨b, hb⟩ := V.exists_basis i
  have : {j : Σ s, Fin (ν s i) | r.1 ≤ j.1.1} = Set.univ := Set.eq_univ_of_forall fun j =>
    not_lt.1 fun hj => (Fin.cast (h j.1 hj) j.2).elim0
  rw [hb, this, Set.image_univ, b.span_eq]

/-- A step is zero in the degrees where the later quotients vanish. -/
theorem sub_eq_bot (V : PartialFlag R d ν) {r : Fin (m + 1)} {i : I}
    (h : ∀ s, r ≤ s.castSucc → ν s i = 0) : V.sub r i = ⊥ := by
  obtain ⟨b, hb⟩ := V.exists_basis i
  have : {j : Σ s, Fin (ν s i) | r.1 ≤ j.1.1} = ∅ := Set.eq_empty_of_forall_notMem fun j hj =>
    (Fin.cast (h j.1 hj) j.2).elim0
  rw [hb, this, Set.image_empty, Submodule.span_empty]

/-- The step with number `r` has the rank of the later quotients together. -/
theorem finrank_sub [Nontrivial R] (V : PartialFlag R d ν) (r : Fin (m + 1)) (i : I) :
    finrank R (V.sub r i) = ∑ s with r ≤ s.castSucc, ν s i := by
  classical
  obtain ⟨b, hb⟩ := V.exists_basis i
  let J : Finset (Σ s : Fin m, Fin (ν s i)) :=
    Finset.sigma {s | r ≤ s.castSucc} fun _ => Finset.univ
  have h : {j : Σ s : Fin m, Fin (ν s i) | r.1 ≤ j.1.1} = J := by
    ext j
    simp [J, Fin.le_def]
  rw [hb, h, ← Finset.coe_image, finrank_span_finset_eq_card,
    Finset.card_image_of_injective _ b.injective, Finset.card_sigma]
  · simp
  · exact b.linearIndependent.linearIndepOn_id.mono (by simp)

/-- The automorphisms of the graded module act transitively on the flags of type `ν`. -/
theorem exists_linearEquiv (V W : PartialFlag R d ν) :
    ∃ g : ∀ i, (Fin (d i) → R) ≃ₗ[R] (Fin (d i) → R),
      ∀ r i, (V.sub r i).map (g i).toLinearMap = W.sub r i := by
  choose b hb using V.exists_basis
  choose c hc using W.exists_basis
  refine ⟨fun i => (b i).equiv (c i) (.refl _), fun r i => ?_⟩
  rw [hb, hc, Submodule.map_span, ← Set.image_comp]
  exact congrArg _ (Set.image_congr fun j _ => (b i).equiv_apply j (c i) (.refl _))

/-- After a change of rings a step contains the image of a vector if and only if the coordinates of
the vector at the earlier blocks become zero. -/
theorem comp_mem_map_iff (φ : R →+* S) (V : PartialFlag R d ν) {r : Fin (m + 1)} {i : I}
    {b : Basis (Σ r : Fin m, Fin (ν r i)) R (Fin (d i) → R)}
    (hb : V.sub r i = Submodule.span R (b '' {j | r.1 ≤ j.1.1})) (v : Fin (d i) → R) :
    φ ∘ v ∈ (V.map φ).sub r i ↔ ∀ j, ¬ r.1 ≤ j.1.1 → φ (b.repr v j) = 0 := by
  obtain ⟨c, hc⟩ := exists_basis_comp φ b
  have h : φ ∘ v = ∑ j, φ (b.repr v j) • c j := funext fun a => by
    have e := congrArg φ (congrFun (b.sum_repr v) a).symm
    simpa [hc, Finset.sum_apply] using e
  rw [V.sub_map φ hb, Set.image_image]
  simp only [← hc]
  rw [c.mem_span_image, Set.subset_def]
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, h, c.repr_sum_self]
  exact forall_congr' fun j => not_imp_comm

/-- A change of rings along an injective homomorphism keeps the vectors of a flag. -/
theorem comp_mem_map_iff_of_injective {φ : R →+* S} (hφ : Function.Injective φ)
    (V : PartialFlag R d ν) (r : Fin (m + 1)) (i : I) (v : Fin (d i) → R) :
    φ ∘ v ∈ (V.map φ).sub r i ↔ v ∈ V.sub r i := by
  obtain ⟨b, hb⟩ := V.exists_basis i
  have h := comp_mem_map_iff (.id R) V (hb r) v
  rw [V.map_id] at h
  rw [comp_mem_map_iff φ V (hb r)]
  exact Iff.trans (by simp only [map_eq_zero_iff φ hφ, RingHom.id_apply]) h.symm

end Flags

section Families

variable {m : ℕ} {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ}
  {ν : Fin m → I → ℕ} {T : Scheme.{u}}

/-- A family over the spectrum of a field is a representation with a flag that its matrices
preserve. -/
theorem exists_equiv_points {K : Type u} [Field K] :
    ∃ e : StableFlag out inn k d ν (Spec (.of K)) ≃
        {p : (Spec (.of K) ⟶ repSpace out inn k d) × PartialFlag K d ν //
          ∀ r h, ∀ v ∈ p.2.sub r (out h), (fieldMatrix p.1 h).mulVec v ∈ p.2.sub r (inn h)},
      ∀ V, (e V).1.1 = V.rep ∧ ∀ t, (e V).1.2.map (fieldToStalk K t) = V.flag t := by
  have hM (x : Spec (.of K) ⟶ repSpace out inn k d) (h : Ω) (t) :
      (fieldMatrix x h).map (fieldToStalk K t) =
        (pointMatrix x h).map ((Spec (.of K)).presheaf.germ ⊤ t trivial) := by
    ext a b
    simp [fieldMatrix, fieldToStalk]
  let o : Spec (.of K) := (default : PrimeSpectrum K)
  let ε := RingEquiv.ofBijective (fieldToStalk K o) (fieldToStalk_bijective K o)
  have hε (V : StableFlag out inn k d ν (Spec (.of K))) (t : Spec (.of K)) :
      ((V.flag o).map ε.symm.toRingHom).map (fieldToStalk K t) = V.flag t := by
    obtain rfl : t = o := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [PartialFlag.map_map]
    exact (congrArg (V.flag o).map (RingHom.ext ε.apply_symm_apply)).trans (V.flag o).map_id
  refine ⟨
    { toFun V := ⟨(V.rep, (V.flag o).map ε.symm.toRingHom), fun r h v hv => ?_⟩
      invFun p :=
        { rep := p.1.1
          flag t := p.1.2.map (fieldToStalk K t)
          exists_map_eq t := ⟨⊤, trivial, p.1.2.map (Scheme.ΓSpecIso (.of K)).inv.hom,
            fun s hs => p.1.2.map_map _ _⟩
          stable t r h v hv := hM p.1.1 h t ▸ mulVec_mem_span_comp_image _ (p.2 r h) hv }
      left_inv V := StableFlag.ext rfl (funext (hε V))
      right_inv p := Subtype.ext (Prod.ext rfl ((p.1.2.map_map _ _).trans ((congrArg p.1.2.map
        (RingHom.ext ε.symm_apply_apply)).trans p.1.2.map_id))) }, fun V => ⟨rfl, hε V⟩⟩
  have e : ((fieldMatrix V.rep h).map (fieldToStalk K o)).map ε.symm.toRingHom =
      fieldMatrix V.rep h := Matrix.ext fun a b => ε.symm_apply_apply _
  exact e ▸ hM V.rep h o ▸ mulVec_mem_span_comp_image ε.symm.toRingHom (V.stable o r h) hv

/-- Families on the members of an open cover that agree on the intersections come from a unique
family. -/
theorem existsUnique_glue [Finite I] (𝒰 : T.OpenCover) (V : ∀ j, StableFlag out inn k d ν (𝒰.X j))
    (hV : ∀ j j', (V j).pullback (Limits.pullback.fst (𝒰.f j) (𝒰.f j')) =
      (V j').pullback (Limits.pullback.snd (𝒰.f j) (𝒰.f j'))) :
    ∃! W : StableFlag out inn k d ν T, ∀ j, W.pullback (𝒰.f j) = V j := by
  let E := (stableFlagFunctor out inn k d ν).representableBy
  have hE {T' T'' : Scheme.{u}} (f : T'' ⟶ T') (g : T' ⟶ _) :
      E.homEquiv (f ≫ g) = StableFlag.pullback f (E.homEquiv g) := E.homEquiv_comp f g
  choose f hf using fun j => E.homEquiv.surjective (V j)
  have hf' (j j') : Limits.pullback.fst (𝒰.f j) (𝒰.f j') ≫ f j =
      Limits.pullback.snd (𝒰.f j) (𝒰.f j') ≫ f j' := E.homEquiv.injective (by
    rw [hE, hE, hf, hf, hV])
  refine ⟨E.homEquiv (𝒰.glueMorphisms f hf'), fun j => ?_, fun W hW => ?_⟩
  · rw [← hE, 𝒰.ι_glueMorphisms, hf]
  · obtain ⟨g, rfl⟩ := E.homEquiv.surjective W
    refine congrArg _ (𝒰.hom_ext _ _ fun j => E.homEquiv.injective ?_)
    rw [hE, hW, 𝒰.ι_glueMorphisms, hf]

/-- The steps are subsheaves: the points at which a given vector of functions lies in the part of
degree `i` of the step with number `r` form an open set. -/
theorem isOpen_setOf_mem (V : StableFlag out inn k d ν T) (r : Fin (m + 1)) (i : I)
    (v : Fin (d i) → Γ(T, ⊤)) :
    IsOpen {t | T.presheaf.germ ⊤ t trivial ∘ v ∈ (V.flag t).sub r i} := by
  refine isOpen_iff_eventually.2 fun t ht => ?_
  obtain ⟨U, hU, W, hW⟩ := V.exists_map_eq t
  obtain ⟨b, hb⟩ := W.exists_basis i
  let x := b.repr (T.presheaf.map (homOfLE le_top : U ⟶ ⊤).op ∘ v)
  have key (s : T) (hs : s ∈ U) : T.presheaf.germ ⊤ s trivial ∘ v ∈ (V.flag s).sub r i ↔
      ∀ j, ¬ r.1 ≤ j.1.1 → T.presheaf.germ U s hs (x j) = 0 := by
    rw [← hW s hs]
    refine Iff.trans (Eq.to_iff ?_) (comp_mem_map_iff (T.presheaf.germ U s hs).hom W (hb r) _)
    exact congrArg (· ∈ _) (funext fun a => (T.presheaf.germ_res_apply _ s hs (v a)).symm)
  have h (j) (hj : ¬ r.1 ≤ j.1.1) :
      ∀ᶠ s in nhds t, ∀ hs : s ∈ U, T.presheaf.germ U s hs (x j) = 0 := by
    obtain ⟨W, hW, i, i', e⟩ := T.presheaf.germ_eq t hU hU (x j) 0
      (((key t hU).1 ht j hj).trans (map_zero _).symm)
    filter_upwards [W.isOpen.mem_nhds hW] with s hs hs'
    rw [← T.presheaf.germ_res_apply i s hs, e, map_zero, map_zero]
  filter_upwards [U.isOpen.mem_nhds hU, Filter.eventually_all.2 fun j =>
    Filter.eventually_imp_distrib_left.2 (h j)] with s hs hs'
  exact (key s hs).2 fun j hj => hs' j hj hs

/-- Let the quotient with number `r` of the flags consist of the parts at the vertices `i` with
`s i = r`, and let no arrow lead to a vertex of an earlier quotient. Then every representation
stabilises exactly one flag of this type. -/
theorem existsUnique_rep_eq {s : I → Fin m} (hν : ∀ r i, ν r i = if r = s i then d i else 0)
    (hs : ∀ h, s (out h) ≤ s (inn h)) (x : T ⟶ repSpace out inn k d) :
    ∃! V : StableFlag out inn k d ν T, V.rep = x := by
  have key {R : Type u} [CommRing R] (V : PartialFlag R d ν) (r : Fin (m + 1)) (i : I) :
      V.sub r i = if r ≤ (s i).castSucc then ⊤ else ⊥ := by
    split_ifs with hr
    · exact sub_eq_top V fun q hq => (hν q i).trans
        (if_neg (Fin.castSucc_lt_castSucc_iff.1 (hq.trans_le hr)).ne)
    · exact sub_eq_bot V fun q hq => (hν q i).trans
        (if_neg (Fin.castSucc_lt_castSucc_iff.1 ((not_le.1 hr).trans_le hq)).ne')
  let F : PartialFlag Γ(T, ⊤) d ν := .ofBasis _ fun i => ⟨(Pi.basisFun _ _).reindex
    (finSigmaFinEquiv.trans (finCongr (by simp [hν]))).symm, fun _ => rfl⟩
  refine ⟨⟨x, fun t => F.map (T.presheaf.germ ⊤ t trivial).hom, fun t => ⟨⊤, trivial, F,
    fun _ _ => rfl⟩, fun t r h v hv => ?_⟩, rfl, fun V hV => StableFlag.ext hV (funext fun t =>
      PartialFlag.ext (funext₂ fun r i => (key _ r i).trans (key _ r i).symm))⟩
  rw [key] at hv ⊢
  by_cases hr : r ≤ (s (out h)).castSucc
  · rw [if_pos (hr.trans (Fin.castSucc_le_castSucc_iff.2 (hs h)))]
    trivial
  · rw [if_neg hr, Submodule.mem_bot] at hv
    rw [hv, Matrix.mulVec_zero]
    exact zero_mem _

/-- An arrow acts as zero if it leads from a vertex where a step of the flag is everything to a
vertex where this step is zero. -/
theorem pointMatrix_eq_zero (V : StableFlag out inn k d ν T) (r : Fin (m + 1)) (h : Ω)
    (h₀ : ∀ s, s.castSucc < r → ν s (out h) = 0) (h₁ : ∀ s, r ≤ s.castSucc → ν s (inn h) = 0) :
    pointMatrix V.rep h = 0 := by
  refine Matrix.ext fun a b => section_ext fun t => ?_
  have h₂ := V.stable t r h (Pi.single b 1) (sub_eq_top (V.flag t) h₀ ▸ trivial)
  rw [sub_eq_bot _ h₁, Submodule.mem_bot, Matrix.mulVec_single_one] at h₂
  exact (congrFun h₂ a).trans (map_zero _).symm

/-- The automorphisms of the graded module act on the families: they conjugate the matrices and move
the steps of the flag. -/
theorem exists_action [Finite I] (V : StableFlag out inn k d ν T)
    (g : ∀ i, GL (Fin (d i)) Γ(T, ⊤)) : ∃ W : StableFlag out inn k d ν T,
      (∀ h, pointMatrix W.rep h = (g (inn h)).1 * pointMatrix V.rep h * (g (out h))⁻¹.1) ∧
      ∀ t r i, (W.flag t).sub r i =
        ((V.flag t).sub r i).map ((g i).1.map (T.presheaf.germ ⊤ t trivial)).mulVecLin :=
  ⟨(stableFlagFunctorIso out inn k d ν).inv.app (op T)
    ⟨(repAct g V.rep, fun i => (V.part i).act (g i)), IsStableFlag.act (V := V.part) V.stable g⟩,
    pointMatrix_repAct g V.rep, fun _ _ _ => rfl⟩

/-- A family over the fraction field of a valuation ring extends in exactly one way to the ring if
its representation does. This is the valuative criterion for the projection to the space of
representations to be proper. -/
theorem existsUnique_extension [Finite I] [Finite Ω] {R K : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (x : Spec (.of R) ⟶ repSpace out inn k d) (V : StableFlag out inn k d ν (Spec (.of K)))
    (hV : V.rep = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ x) :
    ∃! W : StableFlag out inn k d ν (Spec (.of R)),
      W.rep = x ∧ W.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) = V := by
  let E := flagSchemeRepresentableBy out inn k d ν
  have hE {T : Scheme.{u}} (f : T ⟶ flagScheme out inn k d ν) :
      f ≫ flagMap out inn k d ν = (E.homEquiv f).rep := by
    rw [← Category.comp_id f, E.homEquiv_comp, Category.comp_id]
    rfl
  have hP := isProper_flagMap out inn k d ν
  rw [IsProper.eq_valuativeCriterion] at hP
  obtain ⟨v, rfl⟩ := E.homEquiv.surjective V
  obtain ⟨⟨⟨l⟩, hl⟩⟩ := hP.1.1.1 ⟨R, K, v, x, ⟨(hE v).trans hV⟩⟩
  refine ⟨E.homEquiv l.l, ⟨(hE l.l).symm.trans l.fac_right,
    (E.homEquiv_comp _ l.l).symm.trans (congrArg E.homEquiv l.fac_left)⟩, fun W hW => ?_⟩
  obtain ⟨w, rfl⟩ := E.homEquiv.surjective W
  exact congrArg (fun l => E.homEquiv l.l) (hl ⟨w, E.homEquiv.injective
    ((E.homEquiv_comp _ w).trans hW.2), (hE w).trans hW.1⟩)

end Families

section Representations

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ}

/-- The points of the space of representations over a field `K` are the families of matrices. -/
theorem existsUnique_point {K : Type u} [Field K] (s : Spec (.of K) ⟶ Spec (.of k))
    (B : ∀ h, Matrix (Fin (d (inn h))) (Fin (d (out h))) K) :
    ∃! x : Spec (.of K) ⟶ repSpace out inn k d,
      x ≫ (repSpace out inn k d ↘ Spec (.of k)) = s ∧
        ∀ h a b, (Scheme.ΓSpecIso (.of K)).hom (pointMatrix x h a b) = B h a b := by
  obtain ⟨x, ⟨hx, hB⟩, hu⟩ := existsUnique_fieldMatrix s B
  exact ⟨x, ⟨hx, fun h a b => congrFun (congrFun (congrFun hB h) a) b⟩,
    fun y ⟨hy, hyB⟩ => hu y ⟨hy, funext fun h => Matrix.ext (hyB h)⟩⟩

/-- The space of representations has the dimension `∑ d (inn h) d (out h)`. -/
theorem topologicalKrullDim_repSpace [Fintype Ω] : topologicalKrullDim (repSpace out inn k d) =
    ((∑ h, d (inn h) * d (out h) : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_affineSpace]
  simp [Nat.card_eq_fintype_card]

/-- The automorphisms of the spaces at the vertices act on the space of representations by
conjugation. -/
theorem exists_conjugation (g : ∀ i, GL (Fin (d i)) k) :
    ∃ β : repSpace out inn k d ≅ repSpace out inn k d,
      ∀ {K : Type u} [Field K] [Algebra k K] (x : Spec (.of K) ⟶ repSpace out inn k d),
        x ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          Spec.map (CommRingCat.ofHom (algebraMap k K)) →
        ∀ h, fieldMatrix (x ≫ β.hom) h = (g (inn h)).1.map (algebraMap k K) * fieldMatrix x h *
          (g (out h))⁻¹.1.map (algebraMap k K) :=
  ⟨repConjIso g, fun _ hx => fieldMatrix_comp_repConj g hx⟩

end Representations

end ComparisonTheorems.GeometricCanonicalBasis.StableFlagSanity
