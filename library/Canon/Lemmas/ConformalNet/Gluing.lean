import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.ConformalNet.HaagDuality

/-!
# Gluing representations of a conformal net

Two normal representations of the algebras of overlapping intervals `[a, c]` and `[b, d]` that
agree on the overlap, the first on `[a, b]` commuting with the second, extend to a normal
representation of `[a, d']` for every `d' < d`: a diffeomorphism supported inside `(b, d)` that
moves `d'` to `c` is implemented by a unitary of the second algebra, and conjugation by it turns
the first representation into the extension.

## Main results

* `ConformalNet.Net.IsConformal.rep_ext`: representations are determined by covering pieces.
* `ConformalNet.Net.IsConformal.exists_glue_right`: gluing.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A : Net} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Embeddings with the same values induce the same map. -/
theorem map_congr (A : Net) {I J : Interval} {f g : Interval.Emb I J}
    (h : ∀ t, (f t : ℝ) = g t) (x : (A.alg I).Elements) : A.map f x = A.map g x := by
  rw [Interval.Emb.ext (funext fun t => Subtype.ext (h t))]

/-- A composite map, read as the map of an embedding with the same values. -/
theorem map_map_eq (A : Net) {I J K : Interval} (g : Interval.Emb J K) (f : Interval.Emb I J)
    (k : Interval.Emb I K) (h : ∀ t, (g (f t) : ℝ) = k t) (x : (A.alg I).Elements) :
    A.map g (A.map f x) = A.map k x := by
  rw [← A.map_comp]; exact A.map_congr h x

/-- Normal representations that agree on two covering pieces are equal. -/
theorem IsConformal.rep_ext (hA : A.IsConformal) {I J K : Interval} (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hcov : f.range ∪ g.range = K.carrier)
    (π π' : (A.alg K).Elements →⋆ₐ[ℂ] (G →L[ℂ] G)) (hπ : IsNormalMap fun x => π x)
    (hπ' : IsNormalMap fun x => π' x) (hf : ∀ x, π (A.map f x) = π' (A.map f x))
    (hg : ∀ y, π (A.map g y) = π' (A.map g y)) : π = π' :=
  IsNormalMap.eq_of_eqOn_generators (hA.le_generated f g hcov) π π' hπ hπ' <| by
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨A.map f x, rfl, hf x⟩
    · exact ⟨A.map g y, rfl, hg y⟩

/-- A representation precomposed with an embedding and conjugated by a unitary. -/
theorem exists_conjugated_rep (A : Net) {I K : Interval} (χ : Interval.Emb K I)
    (hχ : χ.IsPreserving) (π : (A.alg I).Elements →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hπ : IsNormalMap fun x => π x) (V : unitary (G →L[ℂ] G)) :
    ∃ π' : (A.alg K).Elements →⋆ₐ[ℂ] (G →L[ℂ] G), IsNormalMap (fun x => π' x) ∧
      ∀ z, π' z = star (V : G →L[ℂ] G) * π (A.map χ z) * V := by
  refine ⟨((Unitary.conjStarAlgAut ℂ (G →L[ℂ] G) (star V) :
      (G →L[ℂ] G) →⋆ₐ[ℂ] (G →L[ℂ] G))).comp (π.comp (A.mapHom χ hχ)), ?_, fun z => ?_⟩
  · have h := IsNormalMap.compress (hπ.comp (A.normalMapHom χ hχ)) (V : G →L[ℂ] G)
      (by
        rcases subsingleton_or_nontrivial (G →L[ℂ] G) with h | h
        · simp [Subsingleton.elim (V : G →L[ℂ] G) 0]
        · exact (CStarRing.norm_coe_unitary V).le)
    convert h using 2 with z
    show (Unitary.conjStarAlgAut ℂ (G →L[ℂ] G) (star V)) (π (A.map χ z)) = _
    rw [Unitary.conjStarAlgAut_star_apply, mul_assoc]
    rfl
  · show (Unitary.conjStarAlgAut ℂ (G →L[ℂ] G) (star V)) (π (A.map χ z)) = _
    rw [Unitary.conjStarAlgAut_star_apply]

/-- A function that moves `p` to `q` inside `I`, with its implementing unitary in a representation
of `I`. -/
theorem IsConformal.exists_implementing (hA : A.IsConformal) {I : Interval} {p q : ℝ}
    (hp : p ∈ Ioo I.lo I.hi) (hq : q ∈ Ioo I.lo I.hi)
    (π : (A.alg I).Elements →⋆ₐ[ℂ] (G →L[ℂ] G)) :
    ∃ (F : ℝ → ℝ) (φ : Interval.Emb I I) (u : (A.alg I).Elements) (V : unitary (G →L[ℂ] G)),
      ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ StrictMono F ∧ F p = q ∧
      (∀ x, x ≤ I.lo ∨ I.hi ≤ x → F x = x) ∧ (∀ x, (φ x : ℝ) = F x) ∧
      (V : G →L[ℂ] G) = π u ∧
      ∀ y, π (A.map φ y) = (V : G →L[ℂ] G) * π y * star (V : G →L[ℂ] G) := by
  obtain ⟨F, hF, hF', hFp, ε, hε, hfix⟩ := Interval.Emb.exists_moving_fun hp hq
  have hmono : StrictMono F := strictMono_of_deriv_pos hF'
  have hlo : F I.lo = I.lo := hfix _ (.inl (by linarith))
  have hhi : F I.hi = I.hi := hfix _ (.inr (by linarith))
  have hm : ∀ x ∈ I.carrier, F x ∈ I.carrier := fun x hx =>
    ⟨hlo ▸ hmono.monotone hx.1, hhi ▸ hmono.monotone hx.2⟩
  set φ : Interval.Emb I I := Interval.Emb.ofFun F hF (fun x _ => (hF' x).ne') hm
  have hφr : φ.range = I.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hm x x.2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc I.lt.le hF.continuous.continuousOn
      (by rw [hlo, hhi]; exact hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨u, hu, huA⟩ := hA.innerCovariance φ hφr
    ⟨ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩
  refine ⟨F, φ, u, ⟨π u, ?_⟩, hF, hF', hmono, hFp,
    fun x hx => hfix x (hx.imp (fun h => by linarith) fun h => by linarith), fun x => rfl, rfl,
    fun y => ?_⟩
  · constructor
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.1, _root_.map_one]
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.2, _root_.map_one]
  · show _ = π u * π y * star (π u)
    rw [huA y, _root_.map_mul, _root_.map_mul, StarHomClass.map_star]

section Glue

variable (hA : A.IsConformal) {I₁ I₂ K L M : Interval}
  (π₁ : (A.alg I₁).Elements →⋆ₐ[ℂ] (G →L[ℂ] G)) (hπ₁ : IsNormalMap fun x => π₁ x)
  (π₂ : (A.alg I₂).Elements →⋆ₐ[ℂ] (G →L[ℂ] G)) (hπ₂ : IsNormalMap fun x => π₂ x)

include hA hπ₁ in
/-- **Gluing to the right.**  Let `π₁` and `π₂` represent the algebras of `I₁ = [a, c]` and
`I₂ = [b, d]`, `a < b < c < d`, agree on the overlap `M = [b, c]`, and let `π₁` on `L = [a, b]`
commute with `π₂`. For `K = [a, e]` with `c ≤ e < d` a normal representation of `K` extends `π₁`
and agrees with `π₂` on the intervals inside both `K` and `I₂`. -/
theorem IsConformal.exists_glue_right (hab : I₁.lo < I₂.lo) (hbc : I₂.lo < I₁.hi)
    (hKlo : K.lo = I₁.lo) (hce : I₁.hi ≤ K.hi) (hed : K.hi < I₂.hi)
    (hLlo : L.lo = I₁.lo) (hLhi : L.hi = I₂.lo) (hMlo : M.lo = I₂.lo) (hMhi : M.hi = I₁.hi)
    (l : Interval.Emb L I₁) (hl : ∀ t, (l t : ℝ) = t)
    (m₁ : Interval.Emb M I₁) (hm₁ : ∀ t, (m₁ t : ℝ) = t)
    (m₂ : Interval.Emb M I₂) (hm₂ : ∀ t, (m₂ t : ℝ) = t)
    (hagree : ∀ z, π₁ (A.map m₁ z) = π₂ (A.map m₂ z))
    (hcomm : ∀ x y, Commute (π₁ (A.map l x)) (π₂ y)) :
    ∃ π : (A.alg K).Elements →⋆ₐ[ℂ] (G →L[ℂ] G), IsNormalMap (fun z => π z) ∧
      (∀ (k : Interval.Emb I₁ K), (∀ t, (k t : ℝ) = t) → ∀ x, π (A.map k x) = π₁ x) ∧
      ∀ (J : Interval) (k : Interval.Emb J K) (k₂ : Interval.Emb J I₂),
        (∀ t, (k t : ℝ) = t) → (∀ t, (k₂ t : ℝ) = t) →
          ∀ y, π (A.map k y) = π₂ (A.map k₂ y) := by
  have hbI : I₂.lo < K.hi := hbc.trans_le hce
  obtain ⟨F, φ, u, V, hF, hF', hmono, hFq, hFfix, hφF, hV, hVA⟩ :=
    hA.exists_implementing (p := K.hi) (q := I₁.hi)
      ⟨hbI, hed⟩ ⟨hbc, hce.trans_lt hed⟩ π₂
  -- the map `χ : K → I₁`, the identity on `[a, b]` and `φ` on `[b, e]`
  set χ : Interval.Emb K I₁ := Interval.Emb.ofFun F hF (fun x _ => (hF' x).ne') fun x hx =>
    ⟨by rw [← hFfix I₁.lo (.inl hab.le), ← hKlo]; exact hmono.monotone hx.1,
      hFq ▸ hmono.monotone hx.2⟩
  have hχp : χ.IsPreserving := fun x y h => hmono h
  have hχl : ∀ t : K.carrier, (t : ℝ) ≤ I₂.lo → (χ t : ℝ) = t := fun t ht => hFfix t (.inl ht)
  have hχr : ∀ (t : K.carrier) (s : I₂.carrier), (t : ℝ) = s → (χ t : ℝ) = φ s :=
    fun t s h => by rw [hφF, ← h]; rfl
  obtain ⟨π, hπn, hπ⟩ := A.exists_conjugated_rep χ hχp π₁ hπ₁ V
  have hfixed : ∀ x, star (V : G →L[ℂ] G) * π₁ (A.map l x) * V = π₁ (A.map l x) := fun x => by
    rw [mul_assoc, hV, (hcomm x u).eq, ← mul_assoc, ← hV, Unitary.star_mul_self_of_mem V.2,
      one_mul]
  have hπL : ∀ (k : Interval.Emb L K), (∀ t, (k t : ℝ) = t) →
      ∀ x, π (A.map k x) = π₁ (A.map l x) := fun k hk x => by
    rw [hπ, A.map_map_eq χ k l (fun t => by
      rw [hl, hχl _ (by rw [hk, ← hLhi]; exact t.2.2), hk]), hfixed]
  have hπR : ∀ (J : Interval) (k : Interval.Emb J K) (k₂ : Interval.Emb J I₂),
      (∀ t, (k t : ℝ) = t) → (∀ t, (k₂ t : ℝ) = t) →
        ∀ y, π (A.map k y) = π₂ (A.map k₂ y) := by
    intro J k k₂ hk hk₂ y
    have hmem : (φ.comp k₂).range ⊆ M.carrier := by
      rintro _ ⟨t, rfl⟩
      refine ⟨hMlo ▸ (φ (k₂ t)).2.1, hMhi ▸ ?_⟩
      show (φ (k₂ t) : ℝ) ≤ I₁.hi
      rw [hφF, ← hFq]
      refine hmono.monotone ?_
      rw [hk₂, ← hk]
      exact (k t).2.2
    set w := (φ.comp k₂).corestrict M hmem
    rw [hπ, ← A.map_comp, A.map_congr (g := m₁.comp w) (fun t => by
      show (χ (k t) : ℝ) = m₁ (w t)
      rw [hm₁, hχr (k t) (k₂ t) (by rw [hk, hk₂])]
      rfl) y, A.map_comp, hagree, ← A.map_comp,
      A.map_congr (g := φ.comp k₂) (fun t => hm₂ _) y, A.map_comp, hVA]
    rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem V.2, one_mul, mul_assoc,
      Unitary.star_mul_self_of_mem V.2, mul_one]
  refine ⟨π, hπn, fun k hk x => ?_, hπR⟩
  have hcov : l.range ∪ m₁.range = I₁.carrier := by
    rw [range_eq_Icc_of_forall_eq _ hl, range_eq_Icc_of_forall_eq _ hm₁, hLlo, hLhi, hMlo, hMhi]
    exact Icc_union_Icc_eq_Icc hab.le hbc.le
  have hkp : k.IsPreserving := fun s t h => by
    show (k s : ℝ) < k t
    rw [hk, hk]; exact h
  have := hA.rep_ext l m₁ hcov (π.comp (A.mapHom k hkp)) π₁ (hπn.comp (A.normalMapHom k hkp)) hπ₁
    (fun z => by
      show π (A.map k (A.map l z)) = _
      rw [← A.map_comp]
      exact hπL (k.comp l) (fun t => (hk _).trans (hl t)) z)
    fun z => by
      show π (A.map k (A.map m₁ z)) = _
      rw [← A.map_comp, hagree]
      exact hπR M (k.comp m₁) m₂ (fun t => (hk _).trans (hm₁ t)) hm₂ z
  exact congrArg (fun f : (A.alg I₁).Elements →⋆ₐ[ℂ] (G →L[ℂ] G) => f x) this

end Glue

end Net

end ConformalNet
