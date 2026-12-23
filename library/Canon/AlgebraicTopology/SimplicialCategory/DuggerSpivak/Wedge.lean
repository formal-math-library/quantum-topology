import Canon.AlgebraicTopology.SimplicialCategory.DuggerSpivak

universe u
open CategoryTheory Limits MonoidalCategory Simplicial
attribute [local simp] pushout.inl_desc pushout.inr_desc pushout.inl_desc_assoc
  pushout.inr_desc_assoc

namespace SSet

/-- Maps into `Δ^M` are determined by their values on vertices.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma stdSimplex.hom_ext_of_vertex {A : SSet.{u}} {M : ℕ} {f g : A ⟶ Δ[M]}
    (h : ∀ v : A _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  ext ⟨m⟩ σ
  induction m using SimplexCategory.rec with | _ d => ?_
  refine stdSimplex.ext _ _ fun i ↦ ?_
  have := congrArg (fun y : Δ[M] _⦋0⦌ ↦ y 0)
    (h (A.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ))
  simp only [NatTrans.naturality_apply, stdSimplex.map_apply] at this
  exact this

namespace Necklace

variable (T U : Necklace)

/-- The vertex embedding `k ↦ k` of `T` into `T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
def wedgeInlVert : Fin (T.N + 1) ↪o Fin (T.N + U.N + 1) :=
  OrderEmbedding.ofStrictMono (fun k ↦ ⟨k, by omega⟩) fun _ _ h ↦ h

/-- The vertex embedding `k ↦ N_T + k` of `U` into `T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
def wedgeInrVert : Fin (U.N + 1) ↪o Fin (T.N + U.N + 1) :=
  OrderEmbedding.ofStrictMono (fun k ↦ ⟨T.N + k, by omega⟩) fun _ _ h ↦
    Nat.add_lt_add_left h _

/-- The wedge `T ∨ U` of necklaces: dimension `N_T + N_U`, joins `J_T ∪ (N_T + J_U)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
def wedge : Necklace where
  N := T.N + U.N
  joins := T.joins.map (wedgeInlVert T U).toEmbedding ∪ U.joins.map (wedgeInrVert T U).toEmbedding
  zero_mem := Finset.mem_union_left _ (Finset.mem_map.2 ⟨0, T.zero_mem, rfl⟩)
  last_mem := Finset.mem_union_right _ (Finset.mem_map.2 ⟨Fin.last _, U.last_mem, rfl⟩)

/-- A join of `T ∨ U` is a join of `T` or `N_T` plus a join of `U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma mem_wedge_joins {c : Fin (T.N + U.N + 1)} (hc : c ∈ (T.wedge U).joins) :
    (∃ j ∈ T.joins, (c : ℕ) = j) ∨ ∃ j ∈ U.joins, (c : ℕ) = T.N + j := by
  rcases Finset.mem_union.1 hc with h | h <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  exacts [Or.inl ⟨j, hj, rfl⟩, Or.inr ⟨j, hj, rfl⟩]

/-- The joins of `T` are joins of `T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma inl_mem_wedge_joins {j : Fin (T.N + 1)} (hj : j ∈ T.joins) :
    wedgeInlVert T U j ∈ (T.wedge U).joins :=
  Finset.mem_union_left _ (Finset.mem_map_of_mem _ hj)

/-- The shifted joins of `U` are joins of `T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma inr_mem_wedge_joins {j : Fin (U.N + 1)} (hj : j ∈ U.joins) :
    wedgeInrVert T U j ∈ (T.wedge U).joins :=
  Finset.mem_union_right _ (Finset.mem_map_of_mem _ hj)

/-- The inclusion `T → T ∨ U` of the first necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def wedgeInl :
    (T.toSubcomplex : SSet.{u}) ⟶ ((T.wedge U).toSubcomplex : SSet.{u}) :=
  Subcomplex.lift (T.toSubcomplex.ι ≫
    stdSimplex.map (SimplexCategory.mkHom (wedgeInlVert T U).toOrderHom)) (by
      rintro ⟨m⟩ _ ⟨σ, rfl⟩ c hc p q hpq
      rcases mem_wedge_joins T U hc with ⟨j, hj, hcj⟩ | ⟨j, hj, hcj⟩
      · refine σ.2 j hj p q ⟨?_, ?_⟩
        · have := hpq.1; rw [Fin.lt_def] at this ⊢; exact hcj ▸ this
        · have := hpq.2; rw [Fin.lt_def] at this ⊢; exact hcj ▸ this
      · have h1 := hpq.2
        rw [Fin.lt_def] at h1
        have h2 := (stdSimplex.asOrderHom σ.1 q).isLt
        change (c : ℕ) < (stdSimplex.asOrderHom σ.1 q : ℕ) at h1
        omega)

/-- The inclusion `U → T ∨ U` of the second necklace, shifted by `N_T`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def wedgeInr :
    (U.toSubcomplex : SSet.{u}) ⟶ ((T.wedge U).toSubcomplex : SSet.{u}) :=
  Subcomplex.lift (U.toSubcomplex.ι ≫
    stdSimplex.map (SimplexCategory.mkHom (wedgeInrVert T U).toOrderHom)) (by
      rintro ⟨m⟩ _ ⟨σ, rfl⟩ c hc p q hpq
      have h1 := hpq.1
      have h2 := hpq.2
      rw [Fin.lt_def] at h1 h2
      change (T.N + (stdSimplex.asOrderHom σ.1 p : ℕ)) < c at h1
      change (c : ℕ) < T.N + (stdSimplex.asOrderHom σ.1 q : ℕ) at h2
      rcases mem_wedge_joins T U hc with ⟨j, hj, hcj⟩ | ⟨j, hj, hcj⟩
      · have := j.isLt
        omega
      · refine σ.2 j hj p q ⟨?_, ?_⟩ <;> rw [Fin.lt_def] <;> omega)

variable {T U}

/-- The vertices of the image of a simplex under `T → T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedgeInl_app_val {d : ℕ} (x : (T.toSubcomplex : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (((wedgeInl T U).app _ x).1 i : ℕ) = x.1 i := rfl

/-- The vertices of the image of a simplex under `U → T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedgeInr_app_val {d : ℕ} (x : (U.toSubcomplex : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (((wedgeInr T U).app _ x).1 i : ℕ) = T.N + x.1 i := rfl

variable (T U)

/-- The final vertex of `T` and the initial vertex of `U` agree in `T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedge_w : T.toBipointed.{u}.target ≫ wedgeInl T U = U.toBipointed.{u}.source ≫ wedgeInr T U :=
  (cancel_mono (Subcomplex.ι _)).1 (stdSimplex.hom_ext_of_vertex fun _ ↦
    stdSimplex.ext _ _ fun _ ↦ rfl)

/-- Simplices of a subcomplex of `Δ^N` are determined by their vertices.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma subcomplex_ext {N d : ℕ} {S : (Δ[N] : SSet.{u}).Subcomplex} {x y : (S : SSet.{u}) _⦋d⦌}
    (h : ∀ i, (x.1 i : ℕ) = y.1 i) : x = y :=
  Subtype.ext (stdSimplex.ext _ _ fun i ↦ Fin.ext (h i))

/-- In each degree, `T ∨ U` is the pushout of `T ← Δ⁰ → U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma isPushout_wedge_app (n : SimplexCategoryᵒᵖ) :
    IsPushout (T.toBipointed.{u}.target.app n) (U.toBipointed.{u}.source.app n)
      ((wedgeInl T U).app n) ((wedgeInr T U).app n) := by
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ d => ?_
  have hinl : Function.Injective ((wedgeInl T U).app (Opposite.op ⦋d⦌)) := fun x y h ↦
    subcomplex_ext fun i ↦ by
      simpa only [wedgeInl_app_val] using congrArg (fun z ↦ (z.1 i : ℕ)) h
  have hinr : Function.Injective ((wedgeInr T U).app (Opposite.op ⦋d⦌)) := fun x y h ↦
    subcomplex_ext fun i ↦ by
      have := congrArg (fun z ↦ (z.1 i : ℕ)) h
      simp only [wedgeInr_app_val] at this
      omega
  have : Mono ((wedgeInl T U).app (Opposite.op ⦋d⦌)) := (mono_iff_injective _).2 hinl
  refine Types.isPushout_of_isPullback_of_mono' (r := (wedgeInl T U).app (Opposite.op ⦋d⦌))
    ?_ ?_ fun x y _ _ h ↦ hinr h
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨congr_app (wedge_w T U) _, fun x y _ ↦
      stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _, fun x y h ↦
      ⟨stdSimplex.const 0 0 _, subcomplex_ext fun i ↦ ?_, subcomplex_ext fun i ↦ ?_⟩⟩
    all_goals
      have h1 := congrArg (fun z ↦ (z.1 i : ℕ)) h
      have h2 := (x.1 i).isLt
      change (x.1 i : ℕ) = T.N + (y.1 i : ℕ) at h1
      change (x.1 i : ℕ) < T.N + 1 at h2
    · change T.N = (x.1 i : ℕ)
      omega
    · change 0 = (y.1 i : ℕ)
      omega
  · refine Set.eq_univ_of_forall fun σ ↦ ?_
    have hmono : ∀ i j : Fin (d + 1), i ≤ j → (σ.1 i : ℕ) ≤ σ.1 j :=
      fun i j hij ↦ stdSimplex.monotone_apply σ.1 hij
    have hσ : ∀ c ∈ (T.wedge U).joins, ∀ p q : Fin (d + 1),
        ¬ ((σ.1 p : ℕ) < c ∧ (c : ℕ) < σ.1 q) :=
      fun c hc p q h ↦ σ.2 c hc p q ⟨Fin.lt_def.2 h.1, Fin.lt_def.2 h.2⟩
    by_cases hl : (σ.1 (Fin.last d) : ℕ) ≤ T.N
    · refine Or.inl ⟨⟨stdSimplex.objMk ⟨fun i ↦ ⟨σ.1 i, ?_⟩, fun i j hij ↦ ?_⟩, ?_⟩, ?_⟩
      · have := hmono i (Fin.last d) (Fin.le_last i)
        change (σ.1 i : ℕ) < T.N + 1
        omega
      · exact hmono i j hij
      · intro c hc p q hpq
        exact hσ _ (inl_mem_wedge_joins T U hc) p q ⟨Fin.lt_def.1 hpq.1, Fin.lt_def.1 hpq.2⟩
      · exact subcomplex_ext fun i ↦ rfl
    · have h0 : T.N ≤ (σ.1 0 : ℕ) := by
        by_contra h
        exact hσ _ (inl_mem_wedge_joins T U T.last_mem) 0 (Fin.last d)
          ⟨lt_of_not_ge h, lt_of_not_ge hl⟩
      refine Or.inr ⟨⟨stdSimplex.objMk ⟨fun i ↦ ⟨(σ.1 i : ℕ) - T.N, ?_⟩, fun i j hij ↦ ?_⟩, ?_⟩, ?_⟩
      · have := (σ.1 i).isLt
        change (σ.1 i : ℕ) < T.N + U.N + 1 at this
        change (σ.1 i : ℕ) - T.N < U.N + 1
        omega
      · have := hmono i j hij
        exact Fin.le_def.2 (by change (σ.1 i : ℕ) - T.N ≤ (σ.1 j : ℕ) - T.N; omega)
      · intro c hc p q hpq
        have hp := hmono 0 p (Fin.zero_le p)
        have hq := hmono 0 q (Fin.zero_le q)
        have h1 := Fin.lt_def.1 hpq.1
        have h2 := Fin.lt_def.1 hpq.2
        change (σ.1 p : ℕ) - T.N < c at h1
        change (c : ℕ) < (σ.1 q : ℕ) - T.N at h2
        exact hσ _ (inr_mem_wedge_joins T U hc) p q
          ⟨by change (σ.1 p : ℕ) < T.N + c; omega, by change T.N + (c : ℕ) < σ.1 q; omega⟩
      · refine subcomplex_ext fun i ↦ ?_
        have := hmono 0 i (Fin.zero_le i)
        change T.N + ((σ.1 i : ℕ) - T.N) = σ.1 i
        omega

/-- The necklace `T ∨ U` is the pushout `T ⊔_{Δ⁰} U` (final vertex of `T` glued to the
initial vertex of `U`).
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma isPushout_wedge : IsPushout T.toBipointed.{u}.target U.toBipointed.{u}.source
    (wedgeInl T U) (wedgeInr T U) where
  w := wedge_w T U
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun n ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).2 (isPushout_wedge_app T U n).isColimit⟩

/-- Maps into a subcomplex of `Δ^M` are determined by the vertices of the images.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma toSubcomplex_hom_ext {A : SSet.{u}} {M : ℕ} {S : (Δ[M] : SSet.{u}).Subcomplex}
    {f g : A ⟶ (S : SSet.{u})}
    (h : ∀ (d : ℕ) (σ : A _⦋d⦌) (i : Fin (d + 1)), ((f.app _ σ).1 i : ℕ) = (g.app _ σ).1 i) :
    f = g := by
  ext ⟨m⟩ σ
  induction m using SimplexCategory.rec with | _ d => ?_
  exact subcomplex_ext (h d σ)

/-- The inclusion `T → T ∨ U` preserves the initial basepoint.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma source_comp_wedgeInl :
    T.toBipointed.{u}.source ≫ wedgeInl T U = (T.wedge U).toBipointed.{u}.source :=
  toSubcomplex_hom_ext fun _ _ _ ↦ rfl

/-- The inclusion `U → T ∨ U` preserves the final basepoint.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma target_comp_wedgeInr :
    U.toBipointed.{u}.target ≫ wedgeInr T U = (T.wedge U).toBipointed.{u}.target :=
  toSubcomplex_hom_ext fun _ _ _ ↦ rfl

/-- Maps out of `T ∨ U` are determined by their restrictions to `T` and `U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedge_hom_ext {Y : SSet.{u}} {f g : ((T.wedge U).toSubcomplex : SSet.{u}) ⟶ Y}
    (h₁ : wedgeInl T U ≫ f = wedgeInl T U ≫ g) (h₂ : wedgeInr T U ≫ f = wedgeInr T U ≫ g) :
    f = g :=
  (isPushout_wedge T U).hom_ext h₁ h₂

/-- The isomorphism `T ∨ U ≅ T.toBipointed ⊗ U.toBipointed` of bipointed simplicial sets.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def wedgeIso : (T.wedge U).toBipointed.{u} ≅ T.toBipointed ⊗ U.toBipointed where
  hom := Bipointed.Hom.mk (isPushout_wedge.{u} T U).isoPushout.hom
    ((congrArg (· ≫ _) (source_comp_wedgeInl.{u} T U).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (IsPushout.inl_isoPushout_hom _))))
    ((congrArg (· ≫ _) (target_comp_wedgeInr.{u} T U).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (IsPushout.inr_isoPushout_hom _))))
  inv := Bipointed.Hom.mk (isPushout_wedge.{u} T U).isoPushout.inv
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPushout.inl_isoPushout_inv _)).trans
      (source_comp_wedgeInl.{u} T U)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPushout.inr_isoPushout_inv _)).trans
      (target_comp_wedgeInr.{u} T U)))
  hom_inv_id := Bipointed.Hom.ext (isPushout_wedge.{u} T U).isoPushout.hom_inv_id
  inv_hom_id := Bipointed.Hom.ext (isPushout_wedge.{u} T U).isoPushout.inv_hom_id

/-- The wedge isomorphism restricted to `T` is the first pushout inclusion.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInl_wedgeIso_hom : wedgeInl T U ≫ (wedgeIso.{u} T U).hom.hom = pushout.inl _ _ :=
  IsPushout.inl_isoPushout_hom (isPushout_wedge.{u} T U)

/-- The wedge isomorphism restricted to `U` is the second pushout inclusion.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_wedgeIso_hom : wedgeInr T U ≫ (wedgeIso.{u} T U).hom.hom = pushout.inr _ _ :=
  IsPushout.inr_isoPushout_hom (isPushout_wedge.{u} T U)

/-- The inverse wedge isomorphism on the first summand is `T → T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma inl_wedgeIso_inv : pushout.inl _ _ ≫ (wedgeIso.{u} T U).inv.hom = wedgeInl T U :=
  IsPushout.inl_isoPushout_inv (isPushout_wedge.{u} T U)

/-- The inverse wedge isomorphism on the second summand is `U → T ∨ U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma inr_wedgeIso_inv : pushout.inr _ _ ≫ (wedgeIso.{u} T U).inv.hom = wedgeInr T U :=
  IsPushout.inr_isoPushout_inv (isPushout_wedge.{u} T U)

variable {T U} in
/-- Necklaces with the same dimension and the same joins are equal.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma ext {T T' : Necklace} (hN : T.N = T'.N)
    (hJ : ∀ k : ℕ, (∃ j ∈ T.joins, (j : ℕ) = k) ↔ ∃ j ∈ T'.joins, (j : ℕ) = k) : T = T' := by
  obtain ⟨N, J, _, _⟩ := T
  obtain ⟨N', J', _, _⟩ := T'
  obtain rfl : N = N' := hN
  obtain rfl : J = J' := by
    ext j
    obtain ⟨k, hk, hkj⟩ | h := em (∃ k ∈ J, (k : ℕ) = j)
    · obtain ⟨k', hk', hk'j⟩ := (hJ j).1 ⟨k, hk, hkj⟩
      obtain rfl : k = j := Fin.ext hkj
      obtain rfl : k' = k := Fin.ext hk'j
      exact iff_of_true hk hk'
    · refine iff_of_false (fun hj ↦ h ⟨j, hj, rfl⟩) fun hj ↦ h ((hJ j).2 ⟨j, hj, rfl⟩)
  rfl

/-- The joins of `T ∨ U`, as natural numbers.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma exists_mem_wedge_joins_iff (P : ℕ → Prop) : (∃ j ∈ (T.wedge U).joins, P j) ↔
    (∃ j ∈ T.joins, P j) ∨ ∃ j ∈ U.joins, P (T.N + j) := by
  constructor
  · rintro ⟨j, hj, hP⟩
    rcases mem_wedge_joins T U hj with ⟨i, hi, hij⟩ | ⟨i, hi, hij⟩
    exacts [Or.inl ⟨i, hi, hij ▸ hP⟩, Or.inr ⟨i, hi, hij ▸ hP⟩]
  · rintro (⟨i, hi, hP⟩ | ⟨i, hi, hP⟩)
    exacts [⟨_, inl_mem_wedge_joins T U hi, hP⟩, ⟨_, inr_mem_wedge_joins T U hi, hP⟩]

/-- The necklace `Δ⁰` (`N = 0`, joins `{0}`), the unit of the wedge.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
def point : Necklace := ⟨0, {0}, by decide, by decide⟩

/-- `Δ⁰ ∨ U = U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma point_wedge : point.wedge U = U := by
  refine ext (Nat.zero_add _) fun k ↦ ?_
  rw [exists_mem_wedge_joins_iff (P := fun n ↦ n = k)]
  change ((∃ j ∈ point.joins, (j : ℕ) = k) ∨ ∃ j ∈ U.joins, 0 + (j : ℕ) = k) ↔ _
  simp only [Nat.zero_add]
  refine or_iff_right_of_imp ?_
  rintro ⟨j, hj, rfl⟩
  obtain rfl : j = 0 := Finset.mem_singleton.1 hj
  exact ⟨0, U.zero_mem, rfl⟩

/-- `T ∨ Δ⁰ = T`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedge_point : T.wedge point = T := by
  refine ext rfl fun k ↦ ?_
  rw [exists_mem_wedge_joins_iff (P := fun n ↦ n = k)]
  refine or_iff_left_of_imp ?_
  rintro ⟨j, hj, rfl⟩
  obtain rfl : j = 0 := Finset.mem_singleton.1 hj
  exact ⟨Fin.last _, T.last_mem, rfl⟩

/-- `(T ∨ U) ∨ V = T ∨ (U ∨ V)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedge_assoc (V : Necklace) : (T.wedge U).wedge V = T.wedge (U.wedge V) := by
  refine ext (Nat.add_assoc _ _ _) fun k ↦ ?_
  have hN : (T.wedge U).N = T.N + U.N := rfl
  rw [exists_mem_wedge_joins_iff (P := fun n ↦ n = k),
      exists_mem_wedge_joins_iff (P := fun n ↦ n = k),
    exists_mem_wedge_joins_iff (P := fun n ↦ n = k),
    exists_mem_wedge_joins_iff (P := fun n ↦ T.N + n = k), hN, or_assoc]
  simp only [Nat.add_assoc]

/-- Maps out of the necklace `Δ⁰` are determined by the image of its basepoint.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma point_hom_ext {Y : SSet.{u}} {f g : (point.toSubcomplex : SSet.{u}) ⟶ Y}
    (h : point.toBipointed.{u}.source ≫ f = point.toBipointed.{u}.source ≫ g) : f = g := by
  have hι : point.toSubcomplex.ι ≫ point.toBipointed.{u}.source = 𝟙 _ :=
    toSubcomplex_hom_ext fun d σ i ↦ by
      have := (σ.1 i).isLt
      change 0 = (σ.1 i : ℕ)
      change _ < 0 + 1 at this
      omega
  exact (Category.id_comp f).symm.trans ((congrArg (· ≫ f) hι.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) hι).trans (Category.id_comp g))))))

variable {T U}
variable {T' U' : Necklace}

/-- The wedge `f ∨ g : T ∨ U → T' ∨ U'` of two maps of necklaces.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def wedgeMap (f : T.toBipointed.{u} ⟶ T'.toBipointed)
    (g : U.toBipointed.{u} ⟶ U'.toBipointed) :
    (T.wedge U).toBipointed.{u} ⟶ (T'.wedge U').toBipointed :=
  (wedgeIso T U).hom ≫ (f ⊗ₘ g) ≫ (wedgeIso T' U').inv

/-- `f ∨ g` restricts to `f` on `T`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInl_wedgeMap_hom (f : T.toBipointed.{u} ⟶ T'.toBipointed)
    (g : U.toBipointed.{u} ⟶ U'.toBipointed) :
    wedgeInl T U ≫ (wedgeMap f g).hom = f.hom ≫ wedgeInl T' U' := by
  exact (wedgeInl_wedgeIso_hom_assoc T U _).trans ((pushout.inl_desc_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (f.hom ≫ ·) (inl_wedgeIso_inv T' U'))))

/-- `f ∨ g` restricts to `g` on `U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_wedgeMap_hom (f : T.toBipointed.{u} ⟶ T'.toBipointed)
    (g : U.toBipointed.{u} ⟶ U'.toBipointed) :
    wedgeInr T U ≫ (wedgeMap f g).hom = g.hom ≫ wedgeInr T' U' := by
  exact (wedgeInr_wedgeIso_hom_assoc T U _).trans ((pushout.inr_desc_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (g.hom ≫ ·) (inr_wedgeIso_inv T' U'))))

end Necklace

variable {X : SSet.{u}}

/-- The map `T ∨ U → X` of the composite of `(T, f)` and `(U, g)`: `(f ∨ g) ≫ fold`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def NecklaceOver.compHom {x y z : X _⦋0⦌} (a : NecklaceOver X x y)
    (b : NecklaceOver X y z) :
    (Necklace.wedge a.left b.left).toBipointed.{u} ⟶ Bipointed.of X x z :=
  (Necklace.wedgeIso _ _).hom ≫ (a.hom ⊗ₘ b.hom) ≫ Bipointed.fold X x y z

/-- The composite map `T ∨ U → X` restricts to `f` on `T`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma NecklaceOver.wedgeInl_compHom {x y z : X _⦋0⦌} (a : NecklaceOver X x y)
    (b : NecklaceOver X y z) : Necklace.wedgeInl _ _ ≫ (compHom a b).hom = a.hom.hom := by
  exact (Necklace.wedgeInl_wedgeIso_hom_assoc _ _ _).trans ((pushout.inl_desc_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans
      (Category.comp_id _))))

/-- The composite map `T ∨ U → X` restricts to `g` on `U`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma NecklaceOver.wedgeInr_compHom {x y z : X _⦋0⦌} (a : NecklaceOver X x y)
    (b : NecklaceOver X y z) : Necklace.wedgeInr _ _ ≫ (compHom a b).hom = b.hom.hom := by
  exact (Necklace.wedgeInr_wedgeIso_hom_assoc _ _ _).trans ((pushout.inr_desc_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pushout.inr_desc _ _ _)).trans
      (Category.comp_id _))))

/-- Objects of `Nec/(X, x, y)` with equal necklaces and compatible maps are equal.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma NecklaceOver.ext' {x y : X _⦋0⦌} {a b : NecklaceOver X x y} (h : a.left = b.left)
    (w : a.hom.hom = (eqToHom (congrArg Necklace.toBipointed.{u} h)).hom ≫ b.hom.hom) :
    a = b := by
  obtain ⟨al, ⟨⟨⟩⟩, ah⟩ := a
  obtain ⟨bl, ⟨⟨⟩⟩, bh⟩ := b
  change al = bl at h
  subst h
  obtain rfl : ah = bh := Bipointed.Hom.ext (w.trans (Category.id_comp _))
  rfl

/-- Transport along an equality in `Nec/(X, x, y)` fixes the vertices of simplices.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma NecklaceOver.eqToHom_app_val {x y : X _⦋0⦌} {a b : NecklaceOver X x y} (h : a = b)
    {d : ℕ} (σ : ((a.left : Necklace).toSubcomplex : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (((eqToHom h).left.hom.hom.app _ σ).1 i : ℕ) = σ.1 i := by
  subst h
  rfl

/-- Transport along an equality of necklaces fixes the vertices of simplices.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma Necklace.eqToHom_app_val {T T' : Necklace} (h : T = T') {d : ℕ}
    (σ : (T.toSubcomplex : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (((eqToHom (congrArg Necklace.toBipointed.{u} h)).hom.app _ σ).1 i : ℕ) = σ.1 i := by
  subst h
  rfl

/-- `𝟙 ∨ 𝟙 = 𝟙`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma Necklace.wedgeMap_id (T U : Necklace) :
    Necklace.wedgeMap (𝟙 T.toBipointed.{u}) (𝟙 U.toBipointed) = 𝟙 _ := by
  rw [Necklace.wedgeMap, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]

/-- `(f ≫ f') ∨ (g ≫ g') = (f ∨ g) ≫ (f' ∨ g')`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma Necklace.wedgeMap_comp {T T' T'' U U' U'' : Necklace} (f : T.toBipointed.{u} ⟶ T'.toBipointed)
    (f' : T'.toBipointed ⟶ T''.toBipointed) (g : U.toBipointed.{u} ⟶ U'.toBipointed)
    (g' : U'.toBipointed ⟶ U''.toBipointed) :
    Necklace.wedgeMap (f ≫ f') (g ≫ g') = Necklace.wedgeMap f g ≫ Necklace.wedgeMap f' g' := by
  rw [Necklace.wedgeMap, Necklace.wedgeMap, Necklace.wedgeMap, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc]

/-- The wedge of two maps over `X` is a map over `X` of the composites.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma NecklaceOver.wedgeMap_compHom {x y z : X _⦋0⦌}
    {p q : NecklaceOver X x y × NecklaceOver X y z} (φ : p ⟶ q) :
    Necklace.wedgeMap φ.1.left.hom φ.2.left.hom ≫ compHom q.1 q.2 = compHom p.1 p.2 := by
  have h₁ : φ.1.left.hom ≫ q.1.hom = p.1.hom := CostructuredArrow.w φ.1
  have h₂ : φ.2.left.hom ≫ q.2.hom = p.2.hom := CostructuredArrow.w φ.2
  rw [compHom, compHom, Necklace.wedgeMap, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, h₁, h₂]

/-- The composition functor of `C_nec(X)`: `((T, f), (U, g)) ↦ (T ∨ U, (f ∨ g) ≫ fold)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def NecklaceOver.comp (X : SSet.{u}) (x y z : X _⦋0⦌) :
    NecklaceOver X x y × NecklaceOver X y z ⥤ NecklaceOver X x z where
  obj p := { left := Necklace.wedge p.1.left p.2.left, right := ⟨⟨⟩⟩, hom := compHom p.1 p.2 }
  map φ := CostructuredArrow.homMk
    (InducedCategory.homMk (Necklace.wedgeMap φ.1.left.hom φ.2.left.hom)) (wedgeMap_compHom φ)
  map_id p := CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext
    (Necklace.wedgeMap_id p.1.left p.2.left))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext
    (Necklace.wedgeMap_comp _ _ _ _))

namespace Necklace

variable (T U V : Necklace)

/-- The two basepoints of the necklace `Δ⁰` coincide.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma point_source_eq_target : point.toBipointed.{u}.source = point.toBipointed.{u}.target :=
  toSubcomplex_hom_ext fun _ _ _ ↦ rfl

/-- `U → Δ⁰ ∨ U = U` is the identity.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_point_eqToHom :
    wedgeInr point U ≫ (eqToHom (congrArg toBipointed.{u} (point_wedge U))).hom = 𝟙 _ :=
  toSubcomplex_hom_ext fun _ _ i ↦ (eqToHom_app_val (point_wedge U) _ i).trans (Nat.zero_add _)

/-- `T → T ∨ Δ⁰ = T` is the identity.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInl_point_eqToHom :
    wedgeInl T point ≫ (eqToHom (congrArg toBipointed.{u} (wedge_point T))).hom = 𝟙 _ :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val (wedge_point T) _ i

/-- Associativity of the wedge on the first necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInl_wedgeInl_eqToHom :
    wedgeInl T U ≫ wedgeInl (T.wedge U) V ≫
      (eqToHom (congrArg toBipointed.{u} (wedge_assoc T U V))).hom = wedgeInl T (U.wedge V) :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val (wedge_assoc T U V) _ i

/-- Associativity of the wedge on the middle necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_wedgeInl_eqToHom :
    wedgeInr T U ≫ wedgeInl (T.wedge U) V ≫
      (eqToHom (congrArg toBipointed.{u} (wedge_assoc T U V))).hom =
      wedgeInl U V ≫ wedgeInr T (U.wedge V) :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val (wedge_assoc T U V) _ i

/-- Associativity of the wedge on the last necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_eqToHom :
    wedgeInr (T.wedge U) V ≫ (eqToHom (congrArg toBipointed.{u} (wedge_assoc T U V))).hom =
      wedgeInr U V ≫ wedgeInr T (U.wedge V) :=
  toSubcomplex_hom_ext fun _ _ i ↦
    (eqToHom_app_val (wedge_assoc T U V) _ i).trans (Nat.add_assoc _ _ _)

end Necklace

namespace NecklaceOver

open Necklace

variable {x y z w : X _⦋0⦌}

/-- Left unit: `U → Δ⁰ ∨ U = U` is the identity, over `X`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_eqToHom_idComp {b : NecklaceOver X x y}
    (h : (NecklaceOver.comp X x x y).obj (NecklaceOver.id X x, b) = b) :
    wedgeInr point b.left ≫ (eqToHom h).left.hom.hom = 𝟙 _ :=
  toSubcomplex_hom_ext fun _ _ i ↦ (eqToHom_app_val h _ i).trans (Nat.zero_add _)

/-- Left unit: `U = Δ⁰ ∨ U` is the inclusion of `U`, over `X`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma eqToHom_idComp_symm {b : NecklaceOver X x y}
    (h : b = (NecklaceOver.comp X x x y).obj (NecklaceOver.id X x, b)) :
    (eqToHom h).left.hom.hom = wedgeInr point b.left :=
  toSubcomplex_hom_ext fun _ _ i ↦ (eqToHom_app_val h _ i).trans (Nat.zero_add _).symm

/-- Right unit: `T → T ∨ Δ⁰ = T` is the identity, over `X`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInl_eqToHom_compId {a : NecklaceOver X x y}
    (h : (NecklaceOver.comp X x y y).obj (a, NecklaceOver.id X y) = a) :
    wedgeInl a.left point ≫ (eqToHom h).left.hom.hom = 𝟙 _ :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val h _ i

/-- Right unit: `T = T ∨ Δ⁰` is the inclusion of `T`, over `X`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma eqToHom_compId_symm {a : NecklaceOver X x y}
    (h : a = (NecklaceOver.comp X x y y).obj (a, NecklaceOver.id X y)) :
    (eqToHom h).left.hom.hom = wedgeInl a.left point :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val h _ i

variable {a : NecklaceOver X x y} {b : NecklaceOver X y z} {c : NecklaceOver X z w}

/-- Associativity over `X` on the first necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInl_wedgeInl_eqToHom_assoc'
    (h : (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a, b), c) =
      (NecklaceOver.comp X x y w).obj (a, (NecklaceOver.comp X y z w).obj (b, c))) :
    wedgeInl a.left b.left ≫ wedgeInl (a.left.wedge b.left) c.left ≫ (eqToHom h).left.hom.hom =
      wedgeInl a.left (b.left.wedge c.left) :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val h _ i

/-- Associativity over `X` on the middle necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_wedgeInl_eqToHom_assoc'
    (h : (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a, b), c) =
      (NecklaceOver.comp X x y w).obj (a, (NecklaceOver.comp X y z w).obj (b, c))) :
    wedgeInr a.left b.left ≫ wedgeInl (a.left.wedge b.left) c.left ≫ (eqToHom h).left.hom.hom =
      wedgeInl b.left c.left ≫ wedgeInr a.left (b.left.wedge c.left) :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val h _ i

/-- Associativity over `X` on the last necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
@[reassoc]
lemma wedgeInr_eqToHom_assoc'
    (h : (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a, b), c) =
      (NecklaceOver.comp X x y w).obj (a, (NecklaceOver.comp X y z w).obj (b, c))) :
    wedgeInr (a.left.wedge b.left) c.left ≫ (eqToHom h).left.hom.hom =
      wedgeInr b.left c.left ≫ wedgeInr a.left (b.left.wedge c.left) :=
  toSubcomplex_hom_ext fun _ _ i ↦ (eqToHom_app_val h _ i).trans (Nat.add_assoc _ _ _)

/-- Inverse associativity over `X` on the first necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedgeInl_eqToHom_assoc_symm
    (h : (NecklaceOver.comp X x y w).obj (a, (NecklaceOver.comp X y z w).obj (b, c)) =
      (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a, b), c)) :
    wedgeInl a.left (b.left.wedge c.left) ≫ (eqToHom h).left.hom.hom =
      wedgeInl a.left b.left ≫ wedgeInl (a.left.wedge b.left) c.left :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val h _ i

/-- Inverse associativity over `X` on the middle necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedgeInl_wedgeInr_eqToHom_assoc_symm
    (h : (NecklaceOver.comp X x y w).obj (a, (NecklaceOver.comp X y z w).obj (b, c)) =
      (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a, b), c)) :
    wedgeInl b.left c.left ≫ wedgeInr a.left (b.left.wedge c.left) ≫ (eqToHom h).left.hom.hom =
      wedgeInr a.left b.left ≫ wedgeInl (a.left.wedge b.left) c.left :=
  toSubcomplex_hom_ext fun _ _ i ↦ eqToHom_app_val h _ i

/-- Inverse associativity over `X` on the last necklace.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma wedgeInr_wedgeInr_eqToHom_assoc_symm
    (h : (NecklaceOver.comp X x y w).obj (a, (NecklaceOver.comp X y z w).obj (b, c)) =
      (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a, b), c)) :
    wedgeInr b.left c.left ≫ wedgeInr a.left (b.left.wedge c.left) ≫ (eqToHom h).left.hom.hom =
      wedgeInr (a.left.wedge b.left) c.left :=
  toSubcomplex_hom_ext fun _ _ i ↦ (eqToHom_app_val h _ i).trans (Nat.add_assoc _ _ _).symm

/-- Left unit law of `C_nec(X)` on objects.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma idComp_obj (b : NecklaceOver X x y) :
    (compHom (NecklaceOver.id X x) b).hom =
      (eqToHom (congrArg toBipointed.{u} (point_wedge b.left))).hom ≫ b.hom.hom := by
  refine wedge_hom_ext point b.left ?_ ?_
  · have h1 := wedgeInl_compHom (NecklaceOver.id X x) b
    have h2 : point.toBipointed.{u}.source ≫ wedgeInl point b.left ≫
        (eqToHom (congrArg toBipointed.{u} (point_wedge b.left))).hom ≫ b.hom.hom =
        Bipointed.source (Bipointed.of X x y) :=
      (source_comp_wedgeInl_assoc _ _ _).trans
        ((Bipointed.Hom.source_comp_assoc _ _).trans b.hom.source_comp)
    have h3 : point.toBipointed.{u}.source ≫ (NecklaceOver.id X x).hom.hom =
        Bipointed.source (Bipointed.of X x y) := (NecklaceOver.id X x).hom.source_comp
    exact h1.trans (point_hom_ext (h3.trans h2.symm))
  · have h1 := wedgeInr_compHom (NecklaceOver.id X x) b
    have h2 := wedgeInr_point_eqToHom_assoc.{u} b.left b.hom.hom
    exact h1.trans h2.symm

/-- Left unit law of `C_nec(X)` on morphisms.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma idComp_map {b b' : NecklaceOver X x y} (ψ : b ⟶ b')
    (h₁ : (NecklaceOver.comp X x x y).obj (NecklaceOver.id X x, b) = b)
    (h₂ : b' = (NecklaceOver.comp X x x y).obj (NecklaceOver.id X x, b')) :
    (wedgeMap (𝟙 point.toBipointed.{u}) ψ.left.hom).hom =
      (eqToHom h₁).left.hom.hom ≫ ψ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom := by
  refine wedge_hom_ext point b.left (point_hom_ext ?_) ?_
  · have l1 := wedgeInl_wedgeMap_hom (𝟙 point.toBipointed.{u}) ψ.left.hom
    have l2 := source_comp_wedgeInl.{u} point b'.left
    have L : point.toBipointed.{u}.source ≫ wedgeInl point b.left ≫
        (wedgeMap (𝟙 point.toBipointed.{u}) ψ.left.hom).hom =
        (point.wedge b'.left).toBipointed.source :=
      (congrArg (point.toBipointed.source ≫ ·) (l1.trans (Category.id_comp _))).trans l2
    have r1 := source_comp_wedgeInl_assoc.{u} point b.left
      ((eqToHom h₁).left.hom.hom ≫ ψ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom)
    have r2 := Bipointed.Hom.source_comp_assoc (eqToHom h₁).left.hom
      (ψ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom)
    have r3 := Bipointed.Hom.source_comp_assoc ψ.left.hom (eqToHom h₂).left.hom.hom
    have r4 := (eqToHom h₂).left.hom.source_comp
    exact L.trans (r1.trans (r2.trans (r3.trans r4))).symm
  · have l1 := wedgeInr_wedgeMap_hom (𝟙 point.toBipointed.{u}) ψ.left.hom
    have r1 := wedgeInr_eqToHom_idComp_assoc h₁ (ψ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom)
    have r2 := eqToHom_idComp_symm h₂
    exact l1.trans ((congrArg (ψ.left.hom.hom ≫ ·) r2.symm).trans r1.symm)

/-- Right unit law of `C_nec(X)` on objects.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma compId_obj (a : NecklaceOver X x y) :
    (compHom a (NecklaceOver.id X y)).hom =
      (eqToHom (congrArg toBipointed.{u} (wedge_point a.left))).hom ≫ a.hom.hom := by
  refine wedge_hom_ext a.left point ?_ ?_
  · have h1 := wedgeInl_compHom a (NecklaceOver.id X y)
    have h2 := wedgeInl_point_eqToHom_assoc.{u} a.left a.hom.hom
    exact h1.trans h2.symm
  · have h1 := wedgeInr_compHom a (NecklaceOver.id X y)
    have h3 : point.toBipointed.{u}.source ≫ (NecklaceOver.id X y).hom.hom =
        Bipointed.target (Bipointed.of X x y) := (NecklaceOver.id X y).hom.source_comp
    have h4 := target_comp_wedgeInr_assoc.{u} a.left point
      ((eqToHom (congrArg toBipointed.{u} (wedge_point a.left))).hom ≫ a.hom.hom)
    have h5 := Bipointed.Hom.target_comp_assoc
      (eqToHom (congrArg toBipointed.{u} (wedge_point a.left))) a.hom.hom
    have h6 := a.hom.target_comp
    have h7 := congrArg (· ≫ wedgeInr a.left point ≫
      (eqToHom (congrArg toBipointed.{u} (wedge_point a.left))).hom ≫ a.hom.hom)
      point_source_eq_target.{u}
    exact h1.trans (point_hom_ext (h3.trans (h7.trans (h4.trans (h5.trans h6))).symm))

/-- Right unit law of `C_nec(X)` on morphisms.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma compId_map {a a' : NecklaceOver X x y} (φ : a ⟶ a')
    (h₁ : (NecklaceOver.comp X x y y).obj (a, NecklaceOver.id X y) = a)
    (h₂ : a' = (NecklaceOver.comp X x y y).obj (a', NecklaceOver.id X y)) :
    (wedgeMap φ.left.hom (𝟙 point.toBipointed.{u})).hom =
      (eqToHom h₁).left.hom.hom ≫ φ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom := by
  refine wedge_hom_ext a.left point ?_ (point_hom_ext ?_)
  · have l1 := wedgeInl_wedgeMap_hom φ.left.hom (𝟙 point.toBipointed.{u})
    have r1 := wedgeInl_eqToHom_compId_assoc h₁ (φ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom)
    have r2 := eqToHom_compId_symm h₂
    exact l1.trans ((congrArg (φ.left.hom.hom ≫ ·) r2.symm).trans r1.symm)
  · have l1 := wedgeInr_wedgeMap_hom φ.left.hom (𝟙 point.toBipointed.{u})
    have l2 := target_comp_wedgeInr.{u} a'.left point
    have L : point.toBipointed.{u}.source ≫ wedgeInr a.left point ≫
        (wedgeMap φ.left.hom (𝟙 point.toBipointed.{u})).hom =
        (a'.left.wedge point).toBipointed.target :=
      (congrArg (point.toBipointed.source ≫ ·) (l1.trans (Category.id_comp _))).trans
        ((congrArg (· ≫ wedgeInr a'.left point) point_source_eq_target).trans l2)
    have r0 := congrArg (· ≫ wedgeInr a.left point ≫ (eqToHom h₁).left.hom.hom ≫
      φ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom) point_source_eq_target.{u}
    have r1 := target_comp_wedgeInr_assoc.{u} a.left point
      ((eqToHom h₁).left.hom.hom ≫ φ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom)
    have r2 := Bipointed.Hom.target_comp_assoc (eqToHom h₁).left.hom
      (φ.left.hom.hom ≫ (eqToHom h₂).left.hom.hom)
    have r3 := Bipointed.Hom.target_comp_assoc φ.left.hom (eqToHom h₂).left.hom.hom
    have r4 := (eqToHom h₂).left.hom.target_comp
    exact L.trans (r0.trans (r1.trans (r2.trans (r3.trans r4)))).symm

/-- Associativity of `C_nec(X)` on objects.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma assoc_obj (a : NecklaceOver X x y) (b : NecklaceOver X y z) (c : NecklaceOver X z w) :
    (compHom ((NecklaceOver.comp X x y z).obj (a, b)) c).hom =
      (eqToHom (congrArg toBipointed.{u} (wedge_assoc a.left b.left c.left))).hom ≫
        (compHom a ((NecklaceOver.comp X y z w).obj (b, c))).hom := by
  have l1 := wedgeInl_compHom ((NecklaceOver.comp X x y z).obj (a, b)) c
  have r2 := wedgeInl_compHom a ((NecklaceOver.comp X y z w).obj (b, c))
  have r2' := wedgeInr_compHom a ((NecklaceOver.comp X y z w).obj (b, c))
  refine wedge_hom_ext (a.left.wedge b.left) c.left (wedge_hom_ext a.left b.left ?_ ?_) ?_
  · have l2 := wedgeInl_compHom a b
    have r1 := Necklace.wedgeInl_wedgeInl_eqToHom_assoc.{u} a.left b.left c.left
      (compHom a ((NecklaceOver.comp X y z w).obj (b, c))).hom
    exact ((congrArg (wedgeInl a.left b.left ≫ ·) l1).trans l2).trans (r1.trans r2).symm
  · have l2 := wedgeInr_compHom a b
    have r1 := Necklace.wedgeInr_wedgeInl_eqToHom_assoc.{u} a.left b.left c.left
      (compHom a ((NecklaceOver.comp X y z w).obj (b, c))).hom
    have r3 := wedgeInl_compHom b c
    exact ((congrArg (wedgeInr a.left b.left ≫ ·) l1).trans l2).trans
      (r1.trans ((congrArg (wedgeInl b.left c.left ≫ ·) r2').trans r3)).symm
  · have l3 := wedgeInr_compHom ((NecklaceOver.comp X x y z).obj (a, b)) c
    have r1 := Necklace.wedgeInr_eqToHom_assoc.{u} a.left b.left c.left
      (compHom a ((NecklaceOver.comp X y z w).obj (b, c))).hom
    have r3 := wedgeInr_compHom b c
    exact l3.trans (r1.trans ((congrArg (wedgeInr b.left c.left ≫ ·) r2').trans r3)).symm

/-- Associativity of `C_nec(X)` on morphisms.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma assoc_map {a a' : NecklaceOver X x y} {b b' : NecklaceOver X y z}
    {c c' : NecklaceOver X z w} (φa : a ⟶ a') (φb : b ⟶ b') (φc : c ⟶ c')
    (h₁ : (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a, b), c) =
      (NecklaceOver.comp X x y w).obj (a, (NecklaceOver.comp X y z w).obj (b, c)))
    (h₂ : (NecklaceOver.comp X x y w).obj (a', (NecklaceOver.comp X y z w).obj (b', c')) =
      (NecklaceOver.comp X x z w).obj ((NecklaceOver.comp X x y z).obj (a', b'), c')) :
    (wedgeMap (wedgeMap φa.left.hom φb.left.hom) φc.left.hom).hom =
      (eqToHom h₁).left.hom.hom ≫
        (wedgeMap φa.left.hom (wedgeMap φb.left.hom φc.left.hom)).hom ≫
          (eqToHom h₂).left.hom.hom := by
  have l1 := wedgeInl_wedgeMap_hom (wedgeMap φa.left.hom φb.left.hom) φc.left.hom
  have r2 := wedgeInl_wedgeMap_hom_assoc φa.left.hom (wedgeMap φb.left.hom φc.left.hom)
    (eqToHom h₂).left.hom.hom
  have r2' := wedgeInr_wedgeMap_hom_assoc φa.left.hom (wedgeMap φb.left.hom φc.left.hom)
    (eqToHom h₂).left.hom.hom
  refine wedge_hom_ext (a.left.wedge b.left) c.left (wedge_hom_ext a.left b.left ?_ ?_) ?_
  · have l2 := wedgeInl_wedgeMap_hom_assoc φa.left.hom φb.left.hom
      (wedgeInl (a'.left.wedge b'.left) c'.left)
    have r1 := wedgeInl_wedgeInl_eqToHom_assoc'_assoc h₁
      ((wedgeMap φa.left.hom (wedgeMap φb.left.hom φc.left.hom)).hom ≫ (eqToHom h₂).left.hom.hom)
    have r3 := wedgeInl_eqToHom_assoc_symm h₂
    exact ((congrArg (wedgeInl a.left b.left ≫ ·) l1).trans l2).trans
      (r1.trans (r2.trans (congrArg (φa.left.hom.hom ≫ ·) r3))).symm
  · have l2 := wedgeInr_wedgeMap_hom_assoc φa.left.hom φb.left.hom
      (wedgeInl (a'.left.wedge b'.left) c'.left)
    have r1 := wedgeInr_wedgeInl_eqToHom_assoc'_assoc h₁
      ((wedgeMap φa.left.hom (wedgeMap φb.left.hom φc.left.hom)).hom ≫ (eqToHom h₂).left.hom.hom)
    have r3 := wedgeInl_wedgeMap_hom_assoc φb.left.hom φc.left.hom
      (wedgeInr a'.left (b'.left.wedge c'.left) ≫ (eqToHom h₂).left.hom.hom)
    have r4 := wedgeInl_wedgeInr_eqToHom_assoc_symm h₂
    exact ((congrArg (wedgeInr a.left b.left ≫ ·) l1).trans l2).trans
      (r1.trans ((congrArg (wedgeInl b.left c.left ≫ ·) r2').trans
        (r3.trans (congrArg (φb.left.hom.hom ≫ ·) r4)))).symm
  · have l3 := wedgeInr_wedgeMap_hom (wedgeMap φa.left.hom φb.left.hom) φc.left.hom
    have r1 := wedgeInr_eqToHom_assoc'_assoc h₁
      ((wedgeMap φa.left.hom (wedgeMap φb.left.hom φc.left.hom)).hom ≫ (eqToHom h₂).left.hom.hom)
    have r3 := wedgeInr_wedgeMap_hom_assoc φb.left.hom φc.left.hom
      (wedgeInr a'.left (b'.left.wedge c'.left) ≫ (eqToHom h₂).left.hom.hom)
    have r4 := wedgeInr_wedgeInr_eqToHom_assoc_symm h₂
    exact l3.trans (r1.trans ((congrArg (wedgeInr b.left c.left ≫ ·) r2').trans
      (r3.trans (congrArg (φc.left.hom.hom ≫ ·) r4)))).symm

/-- The necklace `Δ⁰` is a strict left unit for the wedge composition.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma id_comp (x y : X _⦋0⦌) :
    Prod.sectR (NecklaceOver.id X x) _ ⋙ NecklaceOver.comp X x x y = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun b ↦ ext' (point_wedge b.left) (idComp_obj b))
    fun _ _ ψ ↦ CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext
      (Bipointed.Hom.ext (idComp_map ψ _ _)))

/-- The necklace `Δ⁰` is a strict right unit for the wedge composition.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma comp_id (x y : X _⦋0⦌) :
    Prod.sectL _ (NecklaceOver.id X y) ⋙ NecklaceOver.comp X x y y = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun a ↦ ext' (wedge_point a.left) (compId_obj a))
    fun _ _ φ ↦ CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext
      (Bipointed.Hom.ext (compId_map φ _ _)))

/-- The wedge composition is strictly associative.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
lemma comp_assoc (x y z w : X _⦋0⦌) :
    (NecklaceOver.comp X x y z).prod (𝟭 _) ⋙ NecklaceOver.comp X x z w =
      prod.associator _ _ _ ⋙ (𝟭 _).prod (NecklaceOver.comp X y z w) ⋙
        NecklaceOver.comp X x y w :=
  CategoryTheory.Functor.ext
    (fun p ↦ ext' (wedge_assoc p.1.1.left p.1.2.left p.2.left) (assoc_obj p.1.1 p.1.2 p.2))
    fun _ _ φ ↦ CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext
      (Bipointed.Hom.ext (assoc_map φ.1.1 φ.1.2 φ.2 _ _)))

end NecklaceOver

/-- The necklace rigidification `C_nec(X)`: a term of `DuggerSpivakRigidification X`, with
composition the wedge of necklaces (`NecklaceOver.comp`).
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def necklaceRigidification (X : SSet.{u}) : DuggerSpivakRigidification X where
  comp := NecklaceOver.comp X
  compIso _ _ _ := NatIso.ofComponents (fun p ↦ Necklace.wedgeIso p.1.left p.2.left) fun φ ↦ by
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))
  comp_hom _ _ _ _ _ := rfl
  id_comp := NecklaceOver.id_comp
  comp_id := NecklaceOver.comp_id
  assoc := NecklaceOver.comp_assoc

/-- The simplicial category `C_nec(X)`: the vertices of `X`, with mapping spaces
`N(Nec/(X, x, y))`, identities the necklace `Δ⁰` and composition the wedge of necklaces; the
`SSet`-enriched structure is `DuggerSpivakRigidification.enrichedCategory` at
`necklaceRigidification X`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
abbrev CNec (X : SSet.{u}) : Type u := (necklaceRigidification X).Obj

end SSet
