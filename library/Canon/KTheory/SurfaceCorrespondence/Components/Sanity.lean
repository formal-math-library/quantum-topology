/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Components
import Canon.KTheory.SurfaceCorrespondence.Connection.Sanity
import Canon.KTheory.SurfaceCorrespondence.Restriction.Sanity
import Canon.KTheory.SurfaceCorrespondence.SurfaceType.Sanity

/-!
# Tests for `Canon.KTheory.SurfaceCorrespondence.Components`

For a connected surface the correspondence of flat connections is that of
`Canon.KTheory.SurfaceCorrespondence.Restriction`, and cylinders join each incoming circle to an
outgoing one.
-/

noncomputable section

namespace KTheory.ComponentRestrictionSanity

open ConjugationTwisting SurfaceTypeSanity

variable {p q : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The correspondence of a connected surface** is that of its one component. -/
theorem exists_homeomorph_connectedType (g p m : ℕ) :
    ∃ e : (connectedType g p m).Connection G ≃ₜ SurfaceConnection G g p m,
      (∀ (u : Fin (m + 1) → G) x, e (u • x) = u • e x) ∧
      (∀ x, (((connectedType g p m).inMap G).1 x).out =
        ((SurfaceConnection.inMap G g p m).1 (e x)).out) ∧
      ∀ x, ((connectedType g p m).outMap G).1 x = (SurfaceConnection.outMap G g p m).1 (e x) :=
  ⟨Homeomorph.piUnique fun _ : Fin 1 => SurfaceConnection G g p m, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

/-- **The pair of pants**, Exercise 2.15 (i): its flat connections are `G × G`, their restriction to
the incoming circles is the identity, over the diagonal map of gauge transformations, and that to the
outgoing circle is the multiplication. -/
theorem exists_homeomorph_pants :
    ∃ e : (connectedType 0 2 0).Connection G ≃ₜ G × G,
      (∀ u : Fin 1 → G, (connectedType 0 2 0).inHom G u = fun _ => u 0) ∧
      (∀ (u : Fin 1 → G) x, e (u • x) = (u 0 * (e x).1 * (u 0)⁻¹, u 0 * (e x).2 * (u 0)⁻¹)) ∧
      ∀ x, ((((connectedType 0 2 0).inMap G).1 x).out 1).out = (e x).1 ∧
        ((((connectedType 0 2 0).inMap G).1 x).out 0).out = (e x).2 ∧
        (((connectedType 0 2 0).outMap G).1 x 0).out = (e x).1 * (e x).2 := by
  obtain ⟨e, he, hi, ho⟩ := exists_homeomorph_connectedType (G := G) 0 2 0
  obtain ⟨f, hf, h⟩ := SurfaceRestrictionSanity.exists_pants_homeomorph (G := G)
  refine ⟨e.trans f, fun _ => rfl, fun u x => (congrArg f (he u x)).trans (hf u (e x)), fun x => ?_⟩
  rw [hi, ho]
  exact h (e x)

/-- **The cylinder with two outgoing circles**, Exercise 2.15 (ii), is the antidiagonal of `G/G`: up
to gauge transformations its flat connections are a family over `G`, the gauge transformations
between two of this family are the conjugations by one element of `G`, and the holonomies around the
two circles are inverse to each other. -/
theorem exists_antidiagonal :
    ∃ f : G → (connectedType 0 0 1).Connection G,
      (∀ x, ∃ (u : Fin 2 → G) (d : G), u • x = f d) ∧
      (∀ (d d' : G) (u : Fin 2 → G), u • f d = f d' ↔ u 1 = u 0 ∧ u 0 * d * (u 0)⁻¹ = d') ∧
      ∀ d, (((connectedType 0 0 1).outMap G).1 (f d) 0).out = d⁻¹ ∧
        (((connectedType 0 0 1).outMap G).1 (f d) 1).out = d := by
  obtain ⟨e, he, -, ho⟩ := exists_homeomorph_connectedType (G := G) 0 0 1
  obtain ⟨h₁, h₂, h₃⟩ := SurfaceRestrictionSanity.antidiagonal_spec (G := G)
  have hs : ∀ (u : Fin 2 → G) y, u • e.symm y = e.symm (u • y) := fun u y =>
    e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨fun d => e.symm (SurfaceRestrictionSanity.antidiagonal d), fun x => ?_, fun d d' u => ?_,
    fun d => ?_⟩
  · obtain ⟨u, d, h⟩ := h₁ (e x)
    exact ⟨u, d, e.injective (by rw [he, h, e.apply_symm_apply])⟩
  · rw [hs, e.symm.injective.eq_iff]
    exact h₂ d d' u
  · rw [ho, e.apply_symm_apply]
    exact h₃ d

/-- **The circles of a component** have the holonomies of the connection of this component. -/
theorem restrict_component (T : SurfaceType p q) (x : T.Connection G) (i : Fin T.components) :
    (∀ j, ((T.inMap G).1 x).out (T.inCircle ⟨i, j⟩) =
      ((SurfaceConnection.inMap G _ _ _).1 (x i)).out j) ∧
      ∀ k, (T.outMap G).1 x (T.outCircle ⟨i, k⟩) = (SurfaceConnection.outMap G _ _ _).1 (x i) k :=
  ⟨fun _ => congrArg (fun s : Σ i, Fin (T.incoming i) =>
    ((SurfaceConnection.inMap G _ _ _).1 (x s.1)).out s.2) (T.inCircle.symm_apply_apply _),
      fun _ => congrArg (fun s : Σ i, Fin (T.outgoing i + 1) =>
        (SurfaceConnection.outMap G _ _ _).1 (x s.1) s.2) (T.outCircle.symm_apply_apply _)⟩

omit [IsTopologicalGroup G] in
/-- **A gauge transformation restricts** to the incoming circles of a component as its values at the
outgoing circles of this component do. -/
theorem inHom_component (T : SurfaceType p q) (u : Fin q → G) (i : Fin T.components) :
    (fun j => T.inHom G u (T.inCircle ⟨i, j⟩)) =
      SurfaceConnection.inHom G (T.incoming i) (T.outgoing i) fun k => u (T.outCircle ⟨i, k⟩) :=
  funext fun _ => congrArg (fun s : Σ i, Fin (T.incoming i) => u (T.outCircle ⟨s.1, 0⟩))
    (T.inCircle.symm_apply_apply _)

omit [IsTopologicalGroup G] in
/-- **The restriction of a gauge transformation** conjugates the holonomies of the incoming
circles. -/
theorem transport_smul_eq_inHom (T : SurfaceType p q) (u : Fin q → G) (x : T.Connection G)
    (i : Fin T.components) (j : Fin (T.incoming i)) : ((u • x) i).transport (.inr (.inl j)) =
      T.inHom G u (T.inCircle ⟨i, j⟩) * (x i).transport (.inr (.inl j)) *
        (T.inHom G u (T.inCircle ⟨i, j⟩))⁻¹ := by
  have h : T.inHom G u (T.inCircle ⟨i, j⟩) = u (T.outCircle ⟨i, 0⟩) :=
    congrArg (fun s : Σ i, Fin (T.incoming i) => u (T.outCircle ⟨s.1, 0⟩))
      (T.inCircle.symm_apply_apply _)
  rw [h]
  rfl

/-- **A component that is a cylinder** joins its incoming circle to its outgoing one: the holonomies
of a flat connection around them are equal. -/
theorem outMap_of_cylinder (T : SurfaceType p q) (x : T.Connection G) {i : Fin T.components}
    (hg : T.genus i = 0) (hp : T.incoming i = 1) (hm : T.outgoing i = 0) (j : Fin (T.incoming i))
    (k : Fin (T.outgoing i + 1)) :
    (T.outMap G).1 x (T.outCircle ⟨i, k⟩) = ((T.inMap G).1 x).out (T.inCircle ⟨i, j⟩) := by
  have h : ∀ {g r m : ℕ} (y : SurfaceConnection G g r m), g = 0 → r = 1 → m = 0 → ∀ j k,
      (SurfaceConnection.outMap G g r m).1 y k = ((SurfaceConnection.inMap G g r m).1 y).out j := by
    rintro _ _ _ y rfl rfl rfl j k
    rw [Subsingleton.elim j 0, Fin.fin_one_eq_zero k]
    exact SurfaceRestrictionSanity.outMap_cylinder y
  rw [(restrict_component T x i).1, (restrict_component T x i).2]
  exact h (x i) hg hp hm j k

/-- **A component that is a pair of pants** multiplies the holonomies of its incoming circles. -/
theorem outMap_of_pants (T : SurfaceType p q) (x : T.Connection G) {i : Fin T.components}
    (hg : T.genus i = 0) (hp : T.incoming i = 2) (hm : T.outgoing i = 0)
    (k : Fin (T.outgoing i + 1)) : ((T.outMap G).1 x (T.outCircle ⟨i, k⟩)).out =
      (((T.inMap G).1 x).out (T.inCircle ⟨i, Fin.cast hp.symm 1⟩)).out *
        (((T.inMap G).1 x).out (T.inCircle ⟨i, Fin.cast hp.symm 0⟩)).out := by
  have h : ∀ {g r m : ℕ} (y : SurfaceConnection G g r m), g = 0 → ∀ hr : r = 2, m = 0 → ∀ k,
      ((SurfaceConnection.outMap G g r m).1 y k).out =
        (((SurfaceConnection.inMap G g r m).1 y).out (Fin.cast hr.symm 1)).out *
          (((SurfaceConnection.inMap G g r m).1 y).out (Fin.cast hr.symm 0)).out := by
    rintro _ _ _ y rfl rfl rfl k
    rw [Fin.fin_one_eq_zero k]
    exact SurfaceRestrictionSanity.outMap_pants y
  rw [(restrict_component T x i).1, (restrict_component T x i).1, (restrict_component T x i).2]
  exact h (x i) hg hp hm k

/-! ### The numbering of the components and of their circles -/

/-- Two numberings of the same circles by components match on each component. -/
theorem exists_equiv_circles {ι ι' J : Type*} {α : ι → Type*} {β : ι' → Type*}
    (a : (Σ i, α i) ≃ J) (b : (Σ i, β i) ≃ J) (e : ι ≃ ι')
    (h : ∀ j, (b.symm j).1 = e (a.symm j).1) (i : ι) :
    ∃ σ : β (e i) ≃ α i, ∀ y, a ⟨i, σ y⟩ = b ⟨e i, y⟩ := by
  have h₁ : ∀ y : β (e i), ∃ x : α i, a ⟨i, x⟩ = b ⟨e i, y⟩ := fun y => by
    have hy : (a.symm (b ⟨e i, y⟩)).1 = i := e.injective (by rw [← h, b.symm_apply_apply])
    obtain ⟨x, hx⟩ : ∃ x, a.symm (b ⟨e i, y⟩) = ⟨i, x⟩ :=
      ⟨hy ▸ (a.symm (b ⟨e i, y⟩)).2, Sigma.ext hy (by simp)⟩
    exact ⟨x, by rw [← hx, a.apply_symm_apply]⟩
  have h₂ : ∀ x : α i, ∃ y : β (e i), a ⟨i, x⟩ = b ⟨e i, y⟩ := fun x => by
    have hx : (b.symm (a ⟨i, x⟩)).1 = e i := by rw [h, a.symm_apply_apply]
    obtain ⟨y, hy⟩ : ∃ y, b.symm (a ⟨i, x⟩) = ⟨e i, y⟩ :=
      ⟨hx ▸ (b.symm (a ⟨i, x⟩)).2, Sigma.ext hx (by simp)⟩
    exact ⟨y, by rw [← hy, b.apply_symm_apply]⟩
  choose σ hσ using h₁
  refine ⟨Equiv.ofBijective σ ⟨fun y y' hy => ?_, fun x => ?_⟩, hσ⟩
  · exact sigma_mk_injective (b.injective ((hσ y).symm.trans
      ((congrArg (fun x => a ⟨i, x⟩) hy).trans (hσ y'))))
  · obtain ⟨y, hy⟩ := h₂ x
    exact ⟨y, sigma_mk_injective (a.injective ((hσ y).trans hy.symm))⟩

/-- **The correspondence depends on the surface alone.**  Two types of a surface differ by the
numbering of its components and of their circles, so by the circles on which the base points of the
components lie.  They have the same flat connections, with the same gauge transformations and the
same holonomies around the outgoing circles, and with holonomies around the incoming circles that
differ by a gauge transformation. -/
theorem exists_homeomorph_of_isTypeOf
    {W : BordismB (BraidRep.tensorPow BordismB.circle p) (BraidRep.tensorPow BordismB.circle q)}
    {T T' : SurfaceType p q} (hT : T.IsTypeOf W) (hT' : T'.IsTypeOf W) :
    ∃ e : T.Connection G ≃ₜ T'.Connection G, (∀ (u : Fin q → G) x, e (u • x) = u • e x) ∧
      (∀ x, (T'.outMap G).1 (e x) = (T.outMap G).1 x) ∧
      ∀ x j, ∃ z : G, ((T'.inMap G).1 (e x)).out j = z • ((T.inMap G).1 x).out j := by
  obtain ⟨c, hg, hi, ho⟩ := (isTypeOf_iff_exists_equiv W hT).1 hT'
  choose σ hσ using exists_equiv_circles T.inCircle T'.inCircle c hi
  choose ρ hρ using exists_equiv_circles T.outCircle T'.outCircle c ho
  have hr : ∀ {g r m g' r' m' : ℕ}, g = g' → r = r' → m = m' → ∀ (σ : Fin r' ≃ Fin r)
      (ρ : Fin (m' + 1) ≃ Fin (m + 1)), ∃ (e : SurfaceConnection G g r m ≃ₜ
        SurfaceConnection G g' r' m') (z : SurfaceConnection G g r m → Fin r' → G),
        (∀ (u : Fin (m + 1) → G) x, e (u • x) = (u ∘ ρ) • e x) ∧
        (∀ x i, (SurfaceConnection.outMap G g' r' m').1 (e x) i =
          (SurfaceConnection.outMap G g r m).1 x (ρ i)) ∧
        ∀ x j, ((SurfaceConnection.inMap G g' r' m').1 (e x)).out j =
          z x j • ((SurfaceConnection.inMap G g r m).1 x).out (σ j) := by
    rintro g r m _ _ _ rfl rfl rfl σ ρ
    exact SurfaceConnectionSanity.exists_homeomorph_relabel σ ρ
  choose e z he heo hei using fun i => hr (hg i).symm
    (by simpa using (Fintype.card_congr (σ i)).symm)
    (by simpa using (Fintype.card_congr (ρ i)).symm) (σ i) (ρ i)
  let E : T.Connection G ≃ₜ T'.Connection G := (Homeomorph.piCongrRight e).trans
    (Homeomorph.piCongrLeft (Y := fun i => SurfaceConnection G (T'.genus i) (T'.incoming i)
      (T'.outgoing i)) c)
  have hE : ∀ x i, E x (c i) = e i (x i) := fun x i =>
    Equiv.piCongrLeft_apply_apply (fun i => SurfaceConnection G (T'.genus i) (T'.incoming i)
      (T'.outgoing i)) c (fun i => e i (x i)) i
  refine ⟨E, fun u x => funext fun i => ?_, fun x => funext fun k => ?_, fun x j => ?_⟩
  · obtain ⟨i, rfl⟩ := c.surjective i
    refine (hE _ i).trans ((he i (fun k => u (T.outCircle ⟨i, k⟩)) (x i)).trans ?_)
    exact congrArg₂ (fun (v : Fin (T'.outgoing (c i) + 1) → G) y => v • y)
      (funext fun k => congrArg u (hρ i k)) (hE x i).symm
  · obtain ⟨⟨i, k⟩, rfl⟩ := T'.outCircle.surjective k
    obtain ⟨i, rfl⟩ := c.surjective i
    rw [(restrict_component T' (E x) (c i)).2 k, ← hρ, (restrict_component T x i).2, hE]
    exact heo i (x i) k
  · obtain ⟨⟨i, j⟩, rfl⟩ := T'.inCircle.surjective j
    obtain ⟨i, rfl⟩ := c.surjective i
    refine ⟨z i (x i) j, ?_⟩
    rw [(restrict_component T' (E x) (c i)).1 j, ← hσ, (restrict_component T x i).1, hE]
    exact hei i (x i) j

end KTheory.ComponentRestrictionSanity

end
