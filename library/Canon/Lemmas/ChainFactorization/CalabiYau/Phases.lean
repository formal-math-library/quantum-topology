/-
Composites of operations that only emit and operations that only absorb intervals.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.Slots

/-!
# Emission and absorption phases

In the value of a surface of an extended Calabi–Yau category all nodes and outgoing boundaries
first emit named intervals and all discs then absorb them.  This file composes lists of such
operations and moves them past one another with the Koszul sign.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization.UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}

/-- An operation that puts the tags `tags` after any others. -/
structure Emitter (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim) (lab : ι → Λ × Λ) where
  /-- The tags emitted. -/
  tags : List ι
  /-- The degree. -/
  deg : ℤ
  /-- The map beside the tags `S`. -/
  app : ∀ S : List ι, Φ.obj (S.map lab) →ₗ[K] Φ.obj ((S ++ tags).map lab)
  app_mem : ∀ {S : List ι} {p : ℤ} {x : Φ.obj (S.map lab)},
    x ∈ Φ.deg _ p → app S x ∈ Φ.deg _ (p + deg)
  app_relabel : ∀ {S T : List ι}, S.Perm T → (S ++ tags).Nodup → ∀ x : Φ.obj (S.map lab),
    app T (Φ.relabel lab S T x) = Φ.relabel lab (S ++ tags) (T ++ tags) (app S x)

/-- An operation that absorbs the tags `tags` standing after any others. -/
structure Absorber (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim) (lab : ι → Λ × Λ) where
  /-- The tags absorbed. -/
  tags : List ι
  /-- The degree. -/
  deg : ℤ
  /-- The map beside the tags `S`. -/
  app : ∀ S : List ι, Φ.obj ((S ++ tags).map lab) →ₗ[K] Φ.obj (S.map lab)
  app_mem : ∀ {S : List ι} {p : ℤ} {x : Φ.obj ((S ++ tags).map lab)},
    x ∈ Φ.deg _ p → app S x ∈ Φ.deg _ (p + deg)
  app_relabel : ∀ {S T : List ι}, S.Perm T → (S ++ tags).Nodup →
    ∀ x : Φ.obj ((S ++ tags).map lab),
      app T (Φ.relabel lab (S ++ tags) (T ++ tags) x) = Φ.relabel lab S T (app S x)

variable {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ}

namespace Emitter

/-- A disc without inputs emits. -/
noncomputable def ofDisc (g : Disc Λ) (hg : g.source = []) (B : List ι)
    (hB : B.map lab = g.target) : Emitter Φ lab where
  tags := B
  deg := g.deg dim
  app S := Φ.slotAct lab g (show ([] : List ι).map lab = g.source from hg.symm) hB S ∘ₗ
    Φ.relabel lab S (S ++ [])
  app_mem {S p x} hx :=
    Φ.slotAct_mem (lab := lab) (I := []) (hI := hg.symm) (hO := hB) (Φ.relabel_mem hx)
  app_relabel {S T} h hN x := by
    have hS : S.Nodup := hN.of_append_left
    simp only [LinearMap.comp_apply]
    rw [Φ.relabel_trans h, ← Φ.relabel_trans (T := S ++ []) (U := T ++ []) (by simp),
      Φ.slotAct_relabel h (by simpa using hS) hN]

/-- Two emitters commute up to the Koszul sign. -/
def Commutes (c c' : Emitter Φ lab) : Prop :=
  ∀ (S : List ι), ((S ++ c.tags) ++ c'.tags).Nodup → ∀ x : Φ.obj (S.map lab),
    Φ.relabel lab ((S ++ c.tags) ++ c'.tags) ((S ++ c'.tags) ++ c.tags)
        (c'.app (S ++ c.tags) (c.app S x)) =
      (c.deg * c'.deg).negOnePow • c.app (S ++ c'.tags) (c'.app S x)

/-- Two emissions of discs commute by the Koszul rule. -/
theorem commutes_ofDisc {g h : Disc Λ} (hg : g.source = []) (hh : h.source = []) (B C : List ι)
    (hB : B.map lab = g.target) (hC : C.map lab = h.target) :
    (ofDisc (Φ := Φ) g hg B hB).Commutes (ofDisc h hh C hC) := by
  intro S hN x
  simp only [ofDisc] at hN ⊢
  have hS : S.Nodup := hN.of_append_left.of_append_left
  have hp : ((S ++ C) ++ B).Perm ((S ++ B) ++ C) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left S
  have hN' : ((S ++ C) ++ B).Nodup := hp.nodup_iff.2 hN
  have e₀ : S.Perm (S ++ []) := by simp
  have hS' : ((S ++ []) ++ []).Nodup := by simpa using hS
  have hB' : ((S ++ []) ++ B).Nodup := by simpa using hN.of_append_left
  have hC' : ((S ++ []) ++ C).Nodup := by simpa using hN'.of_append_left
  have key := Φ.slotAct_slotAct (g := g) (h := h) (S := S) (I := []) (O := B) (J := []) (M := C)
    (hI := hg.symm) (hO := hB) (hJ := hh.symm) (hM := hC) (lab := lab)
    hS' hB' hC' hN' (Φ.relabel lab (S ++ []) ((S ++ []) ++ []) (Φ.relabel lab S (S ++ []) x))
  have hgS : ∀ z, Φ.slotAct lab g (show ([] : List ι).map lab = g.source from hg.symm) hB (S ++ [])
      (Φ.relabel lab (S ++ []) ((S ++ []) ++ []) z) =
        Φ.relabel lab (S ++ B) ((S ++ []) ++ B)
          (Φ.slotAct lab g (show ([] : List ι).map lab = g.source from hg.symm) hB S z) :=
    fun z => Φ.slotAct_relabel e₀ (by simpa using hS) hN.of_append_left z
  have hhS : ∀ z, Φ.slotAct lab h (show ([] : List ι).map lab = h.source from hh.symm) hC (S ++ [])
      (Φ.relabel lab (S ++ []) ((S ++ []) ++ []) z) =
        Φ.relabel lab (S ++ C) ((S ++ []) ++ C)
          (Φ.slotAct lab h (show ([] : List ι).map lab = h.source from hh.symm) hC S z) :=
    fun z => Φ.slotAct_relabel e₀ (by simpa using hS) hN'.of_append_left z
  rw [Φ.relabel_refl hS', hgS, hhS, Φ.relabel_trans (by simp), Φ.relabel_trans (by simp)] at key
  show Φ.relabel lab _ _ (Φ.slotAct lab h (I := []) hh.symm hC (S ++ B) (Φ.relabel lab _ _
    (Φ.slotAct lab g (I := []) hg.symm hB S (Φ.relabel lab S (S ++ []) x)))) = _
  rw [key, LinearMap.map_smul_of_tower, Φ.relabel_trans hp,
    Φ.relabel_refl hN']
  rfl

/-- The tags emitted by a list, of which the first member acts last. -/
def emitted : List (Emitter Φ lab) → List ι
  | [] => []
  | c :: cs => emitted cs ++ c.tags

/-- The degree of a list of emitters. -/
def totalDeg (cs : List (Emitter Φ lab)) : ℤ := (cs.map Emitter.deg).sum

/-- A list of emitters acting beside the tags `S`, the last member first. -/
noncomputable def emit : ∀ (cs : List (Emitter Φ lab)) (S : List ι),
    Φ.obj (S.map lab) →ₗ[K] Φ.obj ((S ++ emitted cs).map lab)
  | [], S => Φ.relabel lab S (S ++ [])
  | c :: cs, S => Φ.relabel lab ((S ++ emitted cs) ++ c.tags) (S ++ (emitted cs ++ c.tags)) ∘ₗ
      c.app (S ++ emitted cs) ∘ₗ emit cs S

/-- No emitters emit nothing. -/
@[simp]
theorem emitted_nil : emitted ([] : List (Emitter Φ lab)) = [] := rfl

/-- The first emitter acts last. -/
@[simp]
theorem emitted_cons (c : Emitter Φ lab) (cs : List (Emitter Φ lab)) :
    emitted (c :: cs) = emitted cs ++ c.tags := rfl

/-- The tags emitted by a concatenation. -/
theorem emitted_append (cs cs' : List (Emitter Φ lab)) :
    emitted (cs ++ cs') = emitted cs' ++ emitted cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- The first emitter is applied last. -/
theorem emit_cons_apply (c : Emitter Φ lab) (cs : List (Emitter Φ lab)) (S : List ι)
    (x : Φ.obj (S.map lab)) : emit (c :: cs) S x =
      Φ.relabel lab ((S ++ emitted cs) ++ c.tags) (S ++ emitted (c :: cs))
        (c.app (S ++ emitted cs) (emit cs S x)) := rfl

/-- A list of emitters raises the degree by its total degree. -/
theorem emit_mem : ∀ (cs : List (Emitter Φ lab)) {S : List ι} {p : ℤ} {x : Φ.obj (S.map lab)},
    x ∈ Φ.deg _ p → emit cs S x ∈ Φ.deg _ (p + totalDeg cs)
  | [], S, p, x, hx => by
    have h := Φ.relabel_mem (lab := lab) (S := S) (T := S ++ []) hx
    simp only [totalDeg, List.map_nil, List.sum_nil, add_zero]
    exact h
  | c :: cs, S, p, x, hx => by
    have h := Φ.relabel_mem (lab := lab) (T := S ++ emitted (c :: cs))
      (c.app_mem (emit_mem cs hx))
    rwa [show p + totalDeg cs + c.deg = p + totalDeg (c :: cs) by simp [totalDeg]; ring] at h

/-- A list of emitters commutes with reordering the tags beside it. -/
theorem emit_relabel : ∀ (cs : List (Emitter Φ lab)) {S T : List ι}, S.Perm T →
    (S ++ emitted cs).Nodup → ∀ x : Φ.obj (S.map lab),
      emit cs T (Φ.relabel lab S T x) =
        Φ.relabel lab (S ++ emitted cs) (T ++ emitted cs) (emit cs S x)
  | [], S, T, h, _, x => by
    exact (Φ.relabel_trans h x).trans (Φ.relabel_trans (by simp) x).symm
  | c :: cs, S, T, h, hN, x => by
    simp only [emitted_cons, ← List.append_assoc] at hN
    rw [emit_cons_apply, emit_cons_apply, emit_relabel cs h hN.of_append_left,
      c.app_relabel (h.append_right _) hN, Φ.relabel_trans ((h.append_right _).append_right _),
      Φ.relabel_trans (by simp)]

/-- `cs` and `cs'` emit the same tags, in some order, and differ by the sign `(-1) ^ e`. -/
def EmitsLike (cs : List (Emitter Φ lab)) (e : ℤ) (cs' : List (Emitter Φ lab)) : Prop :=
  (emitted cs).Perm (emitted cs') ∧ ∀ S : List ι, (S ++ emitted cs).Nodup →
    ∀ x : Φ.obj (S.map lab), Φ.relabel lab (S ++ emitted cs) (S ++ emitted cs') (emit cs S x) =
      e.negOnePow • emit cs' S x

/-- A further emitter keeps likeness. -/
theorem EmitsLike.cons {cs cs' : List (Emitter Φ lab)} {e : ℤ} (h : EmitsLike cs e cs')
    (c : Emitter Φ lab) : EmitsLike (c :: cs) e (c :: cs') := by
  refine ⟨h.1.append_right _, fun S hN x => ?_⟩
  simp only [emitted_cons, ← List.append_assoc] at hN
  have key := congrArg (c.app (S ++ emitted cs')) (h.2 S hN.of_append_left x)
  rw [c.app_relabel (h.1.append_left S) hN, LinearMap.map_smul_of_tower] at key
  rw [emit_cons_apply, emit_cons_apply, Φ.relabel_trans (by simp), ← LinearMap.map_smul_of_tower,
    ← key, Φ.relabel_trans ((h.1.append_left S).append_right _)]

/-- Neighbouring emitters commute. -/
theorem emitsLike_swap {c c' : Emitter Φ lab} (h : c'.Commutes c) (cs : List (Emitter Φ lab)) :
    EmitsLike (c :: c' :: cs) (c'.deg * c.deg) (c' :: c :: cs) := by
  have hp : (emitted (c :: c' :: cs)).Perm (emitted (c' :: c :: cs)) := by
    simp only [emitted_cons, List.append_assoc]
    exact List.perm_append_comm.append_left _
  refine ⟨hp, fun S hN x => ?_⟩
  simp only [emitted_cons, ← List.append_assoc] at hN
  have hS : (((S ++ emitted cs) ++ c.tags) ++ c'.tags).Nodup := by
    refine List.Perm.nodup_iff ?_ |>.1 hN
    simp only [List.append_assoc]
    exact (List.perm_append_comm.append_left _).append_left S
  simp only [emit_cons_apply]
  have ha : (((S ++ emitted cs) ++ c'.tags)).Perm (S ++ (emitted cs ++ c'.tags)) := by simp
  have hb : (((S ++ emitted cs) ++ c.tags)).Perm (S ++ (emitted cs ++ c.tags)) := by simp
  erw [c.app_relabel ha hN, c'.app_relabel hb hS, Φ.relabel_trans (ha.append_right _),
    Φ.relabel_trans (by simp), Φ.relabel_trans (hb.append_right _),
    ← LinearMap.map_smul_of_tower, ← h _ hN, Φ.relabel_trans]
  simp only [List.append_assoc]
  exact (List.perm_append_comm.append_left _).append_left S

/-- A list of emitters is like itself. -/
theorem EmitsLike.refl (cs : List (Emitter Φ lab)) : EmitsLike cs 0 cs :=
  ⟨List.Perm.refl _, fun S hN x => by
    rw [Φ.relabel_refl hN, Int.negOnePow_zero, one_smul]⟩

/-- Likeness composes, adding the exponents. -/
theorem EmitsLike.trans {cs cs' cs'' : List (Emitter Φ lab)} {e e' : ℤ}
    (h : EmitsLike cs e cs') (h' : EmitsLike cs' e' cs'') : EmitsLike cs (e + e') cs'' := by
  refine ⟨h.1.trans h'.1, fun S hN x => ?_⟩
  rw [← Φ.relabel_trans (T := S ++ emitted cs') (h.1.append_left S), h.2 S hN,
    LinearMap.map_smul_of_tower, h'.2 S ((h.1.append_left S).nodup_iff.1 hN), smul_smul,
    ← Int.negOnePow_add]

/-- Further emitters keep likeness. -/
theorem EmitsLike.prepend {cs cs' : List (Emitter Φ lab)} {e : ℤ} (h : EmitsLike cs e cs') :
    ∀ pre : List (Emitter Φ lab), EmitsLike (pre ++ cs) e (pre ++ cs')
  | [] => h
  | c :: pre => (h.prepend pre).cons c

end Emitter

namespace Absorber

/-- A disc without outputs absorbs. -/
noncomputable def ofDisc (g : Disc Λ) (hg : g.target = []) (A : List ι)
    (hA : A.map lab = g.source) : Absorber Φ lab where
  tags := A
  deg := g.deg dim
  app S := Φ.relabel lab (S ++ []) S ∘ₗ
    Φ.slotAct lab g hA (show ([] : List ι).map lab = g.target from hg.symm) S
  app_mem {S p x} hx :=
    Φ.relabel_mem (Φ.slotAct_mem (lab := lab) (O := []) (hI := hA) (hO := hg.symm) hx)
  app_relabel {S T} h hN x := by
    have hS : (S ++ []).Nodup := by simpa using hN.of_append_left
    simp only [LinearMap.comp_apply]
    rw [Φ.slotAct_relabel h hN hS, Φ.relabel_trans (h.append_right _), Φ.relabel_trans (by simp)]

/-- Two absorbers commute up to the Koszul sign. -/
def Commutes (f f' : Absorber Φ lab) : Prop :=
  ∀ (S : List ι), ((S ++ f.tags) ++ f'.tags).Nodup →
    ∀ x : Φ.obj (((S ++ f.tags) ++ f'.tags).map lab),
      f.app S (f'.app (S ++ f.tags) x) =
        (f.deg * f'.deg).negOnePow • f'.app S (f.app (S ++ f'.tags)
          (Φ.relabel lab ((S ++ f.tags) ++ f'.tags) ((S ++ f'.tags) ++ f.tags) x))

/-- The tags absorbed by a list, of which the first member acts last. -/
def absorbed : List (Absorber Φ lab) → List ι
  | [] => []
  | f :: fs => f.tags ++ absorbed fs

/-- The degree of a list of absorbers. -/
def totalDeg (fs : List (Absorber Φ lab)) : ℤ := (fs.map Absorber.deg).sum

/-- A list of absorbers acting beside the tags `S`, the last member first. -/
noncomputable def absorb : ∀ (fs : List (Absorber Φ lab)) (S : List ι),
    Φ.obj ((S ++ absorbed fs).map lab) →ₗ[K] Φ.obj (S.map lab)
  | [], S => Φ.relabel lab (S ++ []) S
  | f :: fs, S => f.app S ∘ₗ absorb fs (S ++ f.tags) ∘ₗ
      Φ.relabel lab (S ++ (f.tags ++ absorbed fs)) ((S ++ f.tags) ++ absorbed fs)

/-- No absorbers absorb nothing. -/
@[simp]
theorem absorbed_nil : absorbed ([] : List (Absorber Φ lab)) = [] := rfl

/-- The first absorber takes the first tags. -/
@[simp]
theorem absorbed_cons (f : Absorber Φ lab) (fs : List (Absorber Φ lab)) :
    absorbed (f :: fs) = f.tags ++ absorbed fs := rfl

/-- The tags absorbed by a concatenation. -/
theorem absorbed_append (fs fs' : List (Absorber Φ lab)) :
    absorbed (fs ++ fs') = absorbed fs ++ absorbed fs' := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih]

/-- The first absorber is applied last. -/
theorem absorb_cons_apply (f : Absorber Φ lab) (fs : List (Absorber Φ lab)) (S : List ι)
    (x : Φ.obj ((S ++ absorbed (f :: fs)).map lab)) : absorb (f :: fs) S x =
      f.app S (absorb fs (S ++ f.tags)
        (Φ.relabel lab (S ++ absorbed (f :: fs)) ((S ++ f.tags) ++ absorbed fs) x)) := rfl

/-- A list of absorbers raises the degree by its total degree. -/
theorem absorb_mem : ∀ (fs : List (Absorber Φ lab)) {S : List ι} {p : ℤ}
    {x : Φ.obj ((S ++ absorbed fs).map lab)},
    x ∈ Φ.deg _ p → absorb fs S x ∈ Φ.deg _ (p + totalDeg fs)
  | [], S, p, x, hx => by
    have h := Φ.relabel_mem (lab := lab) (S := S ++ []) (T := S) hx
    simp only [totalDeg, List.map_nil, List.sum_nil, add_zero]
    exact h
  | f :: fs, S, p, x, hx => by
    have h := f.app_mem (absorb_mem fs (Φ.relabel_mem (lab := lab)
      (T := (S ++ f.tags) ++ absorbed fs) hx))
    rwa [show p + totalDeg fs + f.deg = p + totalDeg (f :: fs) by simp [totalDeg]; ring] at h

/-- A list of absorbers commutes with reordering the tags beside it. -/
theorem absorb_relabel : ∀ (fs : List (Absorber Φ lab)) {S T : List ι}, S.Perm T →
    (S ++ absorbed fs).Nodup → ∀ x : Φ.obj ((S ++ absorbed fs).map lab),
      absorb fs T (Φ.relabel lab (S ++ absorbed fs) (T ++ absorbed fs) x) =
        Φ.relabel lab S T (absorb fs S x)
  | [], S, T, h, _, x => by
    exact (Φ.relabel_trans (U := T) (h.append_right _) x).trans
      (Φ.relabel_trans (by simp) x).symm
  | f :: fs, S, T, h, hN, x => by
    have hN' : ((S ++ f.tags) ++ absorbed fs).Nodup := by simpa using hN
    rw [absorb_cons_apply, absorb_cons_apply, Φ.relabel_trans (h.append_right _),
      ← Φ.relabel_trans (T := (S ++ f.tags) ++ absorbed fs) (U := (T ++ f.tags) ++ absorbed fs)
        (by simp),
      absorb_relabel fs (h.append_right _) hN', f.app_relabel h hN'.of_append_left]

/-- `fs` and `fs'` absorb the same tags, in some order, and differ by the sign `(-1) ^ e`. -/
def AbsorbsLike (fs : List (Absorber Φ lab)) (e : ℤ) (fs' : List (Absorber Φ lab)) : Prop :=
  (absorbed fs).Perm (absorbed fs') ∧ ∀ S : List ι, (S ++ absorbed fs).Nodup →
    ∀ x : Φ.obj ((S ++ absorbed fs).map lab), absorb fs S x =
      e.negOnePow • absorb fs' S (Φ.relabel lab (S ++ absorbed fs) (S ++ absorbed fs') x)

/-- A further absorber keeps likeness. -/
theorem AbsorbsLike.cons {fs fs' : List (Absorber Φ lab)} {e : ℤ} (h : AbsorbsLike fs e fs')
    (f : Absorber Φ lab) : AbsorbsLike (f :: fs) e (f :: fs') := by
  refine ⟨h.1.append_left _, fun S hN x => ?_⟩
  have hN' : ((S ++ f.tags) ++ absorbed fs).Nodup := by simpa using hN
  rw [absorb_cons_apply, h.2 _ hN', LinearMap.map_smul_of_tower, absorb_cons_apply,
    Φ.relabel_trans (by simp)]
  erw [Φ.relabel_trans ((h.1.append_left _).append_left S)]
  rfl

/-- Neighbouring absorbers commute. -/
theorem absorbsLike_swap {f f' : Absorber Φ lab} (h : f.Commutes f')
    (fs : List (Absorber Φ lab)) :
    AbsorbsLike (f :: f' :: fs) (f.deg * f'.deg) (f' :: f :: fs) := by
  have hp : (absorbed (f :: f' :: fs)).Perm (absorbed (f' :: f :: fs)) := by
    simp only [absorbed_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  refine ⟨hp, fun S hN x => ?_⟩
  have hN' : (((S ++ f.tags) ++ f'.tags) ++ absorbed fs).Nodup := by simpa using hN
  simp only [absorb_cons_apply]
  rw [Φ.relabel_trans (by simp), h _ hN'.of_append_left]
  have hs : ((S ++ f.tags) ++ f'.tags).Perm ((S ++ f'.tags) ++ f.tags) := by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left S
  rw [← absorb_relabel fs hs hN', Φ.relabel_trans (by simp)]
  have hq : (S ++ absorbed (f :: f' :: fs)).Perm ((S ++ f'.tags) ++ absorbed (f :: fs)) := by
    simp only [absorbed_cons, List.append_assoc]
    simpa only [← List.append_assoc] using (hs.append_right (absorbed fs))
  erw [Φ.relabel_trans (hp.append_left S), Φ.relabel_trans hq]

/-- A list of absorbers is like itself. -/
theorem AbsorbsLike.refl (fs : List (Absorber Φ lab)) : AbsorbsLike fs 0 fs :=
  ⟨List.Perm.refl _, fun S hN x => by
    rw [Φ.relabel_refl hN, Int.negOnePow_zero, one_smul]⟩

/-- Likeness composes, adding the exponents. -/
theorem AbsorbsLike.trans {fs fs' fs'' : List (Absorber Φ lab)} {e e' : ℤ}
    (h : AbsorbsLike fs e fs') (h' : AbsorbsLike fs' e' fs'') : AbsorbsLike fs (e + e') fs'' := by
  refine ⟨h.1.trans h'.1, fun S hN x => ?_⟩
  rw [h.2 S hN, h'.2 S ((h.1.append_left S).nodup_iff.1 hN), Φ.relabel_trans (h.1.append_left S),
    smul_smul, ← Int.negOnePow_add]

/-- Further absorbers keep likeness. -/
theorem AbsorbsLike.prepend {fs fs' : List (Absorber Φ lab)} {e : ℤ} (h : AbsorbsLike fs e fs') :
    ∀ pre : List (Absorber Φ lab), AbsorbsLike (pre ++ fs) e (pre ++ fs')
  | [] => h
  | f :: pre => (h.prepend pre).cons f

end Absorber

/-- An emission done after an absorption is one done before it, up to the Koszul sign. -/
def Emitter.PassesAbsorber (c : Emitter Φ lab) (f : Absorber Φ lab) : Prop :=
  ∀ (S : List ι), ((S ++ f.tags) ++ c.tags).Nodup → ∀ x : Φ.obj ((S ++ f.tags).map lab),
    c.app S (f.app S x) = (c.deg * f.deg).negOnePow • f.app (S ++ c.tags)
      (Φ.relabel lab ((S ++ f.tags) ++ c.tags) ((S ++ c.tags) ++ f.tags)
        (c.app (S ++ f.tags) x))

open Emitter Absorber in
/-- A list of emitters passes one absorber. -/
theorem Emitter.emit_app {f : Absorber Φ lab} : ∀ (cs : List (Emitter Φ lab)),
    (∀ c ∈ cs, c.PassesAbsorber f) → ∀ {S : List ι}, ((S ++ f.tags) ++ emitted cs).Nodup →
      ∀ x : Φ.obj ((S ++ f.tags).map lab), emit cs S (f.app S x) =
        (Emitter.totalDeg cs * f.deg).negOnePow • f.app (S ++ emitted cs)
          (Φ.relabel lab ((S ++ f.tags) ++ emitted cs) ((S ++ emitted cs) ++ f.tags)
            (emit cs (S ++ f.tags) x))
  | [], _, S, hN, x => by
    have hN' : (S ++ f.tags).Nodup := by simpa using hN
    rw [show Emitter.totalDeg ([] : List (Emitter Φ lab)) = 0 from rfl, zero_mul,
      Int.negOnePow_zero, one_smul]
    show Φ.relabel lab S (S ++ []) (f.app S x) = f.app (S ++ []) (Φ.relabel lab
      ((S ++ f.tags) ++ []) ((S ++ []) ++ f.tags)
      (Φ.relabel lab (S ++ f.tags) ((S ++ f.tags) ++ []) x))
    rw [Φ.relabel_trans (by simp), f.app_relabel (by simp) hN']
  | c :: cs, h, S, hN, x => by
    have hA : ((((S ++ f.tags) ++ emitted cs)) ++ c.tags).Nodup := by
      simpa only [emitted_cons, List.append_assoc] using hN
    have hp : ((S ++ f.tags) ++ emitted cs).Perm ((S ++ emitted cs) ++ f.tags) := by
      simp only [List.append_assoc]
      exact List.perm_append_comm.append_left S
    have hB := (hp.append_right c.tags).nodup_iff.1 hA
    have hC : (((S ++ emitted cs) ++ c.tags) ++ f.tags).Nodup := by
      refine List.Perm.nodup_iff ?_ |>.1 hB
      simp only [List.append_assoc]
      exact (List.perm_append_comm.append_left _).append_left S
    rw [emit_cons_apply,
      emit_app cs (fun c hc => h c (List.mem_cons_of_mem _ hc)) hA.of_append_left,
      emit_cons_apply, LinearMap.map_smul_of_tower, h c List.mem_cons_self _ hB,
      c.app_relabel hp hA, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul,
      ← Int.negOnePow_add, Φ.relabel_trans (hp.append_right c.tags),
      ← f.app_relabel (by simp) hC, Φ.relabel_trans, Φ.relabel_trans]
    · congr 1
      simp [Emitter.totalDeg]
      ring_nf
    all_goals
      classical
      exact List.perm_iff_count.2 fun a => by
        simp only [emitted_cons, List.count_append]
        omega

open Emitter Absorber in
/-- Emissions done after absorptions are done before them, up to the Koszul sign. -/
theorem Emitter.emit_absorb {cs : List (Emitter Φ lab)} : ∀ (fs : List (Absorber Φ lab)),
    (∀ c ∈ cs, ∀ f ∈ fs, c.PassesAbsorber f) → ∀ {S : List ι},
      ((S ++ absorbed fs) ++ emitted cs).Nodup → ∀ x : Φ.obj ((S ++ absorbed fs).map lab),
        emit cs S (absorb fs S x) = (Emitter.totalDeg cs * Absorber.totalDeg fs).negOnePow •
          absorb fs (S ++ emitted cs)
            (Φ.relabel lab ((S ++ absorbed fs) ++ emitted cs) ((S ++ emitted cs) ++ absorbed fs)
              (emit cs (S ++ absorbed fs) x))
  | [], _, S, hN, x => by
    have hN' : ((S ++ []) ++ emitted cs).Nodup := hN
    rw [show Absorber.totalDeg ([] : List (Absorber Φ lab)) = 0 from rfl, mul_zero,
      Int.negOnePow_zero, one_smul]
    show emit cs S (Φ.relabel lab (S ++ []) S x) = Φ.relabel lab ((S ++ emitted cs) ++ [])
      (S ++ emitted cs) (Φ.relabel lab ((S ++ []) ++ emitted cs) ((S ++ emitted cs) ++ [])
        (emit cs (S ++ []) x))
    erw [emit_relabel cs (by simp) hN']
    exact (Φ.relabel_trans (by simp) _).symm
  | f :: fs, h, S, hN, x => by
    have hN₁ : (((S ++ f.tags) ++ absorbed fs) ++ emitted cs).Nodup := by
      simpa only [absorbed_cons, List.append_assoc] using hN
    have hp : (((S ++ f.tags) ++ absorbed fs) ++ emitted cs).Perm
        (((S ++ f.tags) ++ emitted cs) ++ absorbed fs) := by
      simp only [List.append_assoc]
      exact ((List.perm_append_comm).append_left _).append_left S
    have hN₂ := (hp.nodup_iff.1 hN₁)
    have hq : ((S ++ f.tags) ++ emitted cs).Perm ((S ++ emitted cs) ++ f.tags) := by
      simp only [List.append_assoc]
      exact List.perm_append_comm.append_left S
    rw [absorb_cons_apply, absorb_cons_apply,
      emit_app cs (fun c hc => h c hc f List.mem_cons_self) hN₂.of_append_left,
      emit_absorb fs (fun c hc g hg => h c hc g (List.mem_cons_of_mem _ hg)) hN₁,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add,
      emit_relabel cs (by simp) hN, ← absorb_relabel fs hq hN₂,
      Φ.relabel_trans, Φ.relabel_trans, Φ.relabel_trans]
    · congr 1
      simp [Absorber.totalDeg]
      ring_nf
    all_goals
      classical
      exact List.perm_iff_count.2 fun a => by
        simp only [absorbed_cons, List.count_append]
        omega

end ChainFactorization.UnitalExtendedCalabiYau
